module

public import NonLocalLib.Kernel.DiscreteComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# N14 · Maximum-norm transfer for an exterior Dirichlet problem

Huang and Oberman, arXiv:1311.7691v3, §4, (4.1)–(4.10), pp. 13–16.
https://arxiv.org/pdf/1311.7691v3
PDF SHA-256 eb1dff8be66c6aa8e0c909199dcbedddc4afcb4495971964bd931801d55f05ec.

The grid is indexed by all integers. The zero-offset contribution is zero.
We keep the full infinite sum and apply the positive-barrier comparison on
the finite set of free indices. The argument in the paper assumes a lower
bound for its barrier. A separate lemma below proves a sufficient condition
on a truncated moment for symmetric rows.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N14

open NonLocalLib.Kernel.DiscreteComparison

def A (w u : ℤ → ℝ) : ℤ → ℝ :=
  op (fun _ => w) (fun i j => i + j) (fun _ => 0) u

def cap (x : ℝ) : ℝ := max 0 (4 - x ^ 2)

def barrier (h : ℝ) (i : ℤ) : ℝ := cap (i * h)

def maxNorm (s : Finset ℤ) (hs : s.Nonempty) (u : ℤ → ℝ) : ℝ :=
  s.sup' hs fun i => |u i|

lemma cap_nonneg (x : ℝ) : 0 ≤ cap x := le_max_left _ _

lemma cap_le (x : ℝ) : cap x ≤ 4 :=
  max_le (by norm_num) (sub_le_self _ (sq_nonneg _))

lemma cap_interior {x : ℝ} (hx : |x| < 1) : 3 < cap x := by
  have hs : x ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hx)
  exact lt_of_lt_of_le (by linarith) (le_max_right 0 (4 - x ^ 2))

/-- Unlike the untruncated quadratic, this pair bound stays nonnegative
at arbitrarily large jumps. -/
lemma cap_pair {x : ℝ} (hx : |x| < 1) (z : ℝ) :
    2 * min (z ^ 2) 1 ≤ 2 * cap x - cap (x + z) - cap (x - z) := by
  have hc := cap_interior hx
  have h1 := min_le_right (z ^ 2) (1 : ℝ)
  by_cases hp : 0 ≤ 4 - (x + z) ^ 2
  · by_cases hm : 0 ≤ 4 - (x - z) ^ 2
    · rw [show cap (x+z) = _ from max_eq_right hp, show cap (x-z) = _ from max_eq_right hm]
      have ht : 4 - x ^ 2 ≤ cap x := le_max_right _ _
      linarith only [ht, min_le_left (z ^ 2) (1 : ℝ)]
    · rw [show cap (x-z) = 0 from max_eq_left (le_of_not_ge hm)]
      linarith only [h1, hc, cap_le (x + z)]
  · rw [show cap (x+z) = 0 from max_eq_left (le_of_not_ge hp)]
    linarith only [h1, hc, cap_le (x - z)]

variable {h : ℝ} {w : ℤ → ℝ}

lemma barrierSummable (hw : Summable w) (i : ℤ) :
    Summable (jump (fun _ => w) (fun i j => i + j) (barrier h) i) := by
  apply summableJump hw (B := 4)
  intro j
  rw [barrier, abs_of_nonneg (cap_nonneg _)]
  exact cap_le _

/-- A checkable sufficient criterion for the barrier inequality. The
paper's individual quadrature-weight formulas have to be checked separately. -/
theorem barrierOfTruncatedMoment (hw : Summable w) (hp : ∀ j, 0 ≤ w j)
    (hsym : ∀ j, w (-j) = w j)
    (hm : 1 ≤ ∑' j : ℤ, w j * min (((j : ℝ) * h) ^ 2) 1)
    (i : ℤ) (hi : |(i : ℝ) * h| < 1) :
    1 ≤ A w (barrier h) i := by
  let f := jump (fun _ : ℤ => w) (fun i j => i + j) (barrier h) i
  have hf : Summable f := barrierSummable hw i
  have hr : Summable (fun j => f (-j)) := (Equiv.neg ℤ).summable_iff.mpr hf
  have hs : Summable (fun j : ℤ => w j * min (((j : ℝ) * h) ^ 2) 1) := by
    refine Summable.of_nonneg_of_le (fun j =>
      mul_nonneg (hp j) (le_min (sq_nonneg _) zero_le_one)) ?_ hw
    intro j
    exact mul_le_of_le_one_right (hp j) (min_le_right _ _)
  have hsum : (∑' j : ℤ, 2 * (w j * min (((j : ℝ) * h) ^ 2) 1)) ≤
      ∑' j : ℤ, (f j + f (-j)) := by
    refine Summable.tsum_le_tsum ?_ (hs.mul_left _) (hf.add hr)
    intro j
    simp only [f, jump, barrier, hsym, Int.cast_add, Int.cast_sub, add_mul, sub_mul,
      ← sub_eq_add_neg]
    have hpair := mul_le_mul_of_nonneg_left (cap_pair hi ((j : ℝ) * h)) (hp j)
    linarith only [hpair]
  have flip : (∑' j : ℤ, f (-j)) = ∑' j, f j := (Equiv.neg ℤ).tsum_eq f
  rw [tsum_mul_left, hf.tsum_add hr, flip] at hsum
  rw [A, op, zero_mul, zero_add]
  change 1 ≤ ∑' j, f j
  linarith only [hm, hsum]

variable {s : Finset ℤ}

-- claim: N14-t4-1@1
/-- Theorem 4.1 as a stability implication for the full integer grid.
For nonnegative summable jump weights, assume the paper's barrier inequality
A[(4−x²)₊] ≥ 1 on the free grid, convergent rows on both states, an exact
grid solve and matching exterior data. The maximum error is then at most
four times the maximum residual on the free grid. The barrier hypothesis
is explicit. We do not verify it for every published fractional weight or
derive a truncation order from regularity of the continuum solution. -/
theorem maximumError (hs : s.Nonempty) (hgrid : ∀ i, i ∈ s ↔ |(i : ℝ) * h| < 1)
    (hw : Summable w) (hp : ∀ j, 0 ≤ w j)
    (hB : ∀ i ∈ s, 1 ≤ A w (barrier h) i)
    (u v f : ℤ → ℝ)
    (hu : ∀ i ∈ s, Summable (jump (fun _ => w) (fun i j => i + j) u i))
    (hv : ∀ i ∈ s, Summable (jump (fun _ => w) (fun i j => i + j) v i))
    (hsolve : ∀ i ∈ s, A w v i = f i) (he : ∀ i ∉ s, u i = v i) :
    maxNorm s hs (fun i => u i - v i) ≤ 4 * maxNorm s hs (fun i => A w u i - f i) := by
  let R := maxNorm s hs (fun i => A w u i - f i)
  have hR (i : ℤ) (hi : i ∈ s) : |A w u i - f i| ≤ R :=
    Finset.le_sup' (fun y => |A w u y - f y|) hi
  obtain ⟨i, hi⟩ := hs
  have hr : 0 ≤ R := (abs_nonneg _).trans (hR i hi)
  have hrestricted (j : ℤ) (hj : j ∈ s) :
      1 ≤ restricted s (fun _ => w) (fun i k => i + k) (fun _ => 0) (barrier h) j :=
    (hB j hj).trans (op_le_extend hj hw hp (barrierSummable hw j) (fun _ _ => cap_nonneg _))
  apply Finset.sup'_le
  refine errorBound (fun _ _ => hw) (fun _ _ => hp) hr
    (fun j hj => lt_trans (by norm_num : (0 : ℝ) < 3) (cap_interior ((hgrid j).mp hj)))
    (fun _ _ => cap_le _) hrestricted (fun j hj => sub_eq_zero.mpr (he j hj)) ?_
  intro j hj
  rw [op_sub (hu j hj) (hv j hj)]
  change |A w u j - A w v j| ≤ R
  rw [hsolve j hj]
  exact hR j hj

#print axioms barrierOfTruncatedMoment
#print axioms maximumError

end NonLocalLib.Application.N14
