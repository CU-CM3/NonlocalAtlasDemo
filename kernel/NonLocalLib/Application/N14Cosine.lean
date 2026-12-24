module

public import NonLocalLib.Application.N14
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N14 · A bounded cosine barrier from consistency on one frequency
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N14.Cosine
open MeasureTheory Filter Set
open scoped Topology

open NonLocalLib.Kernel.DiscreteComparison Real

variable {h : ℝ} {w : ℤ → ℝ}

def theta (h : ℝ) (i : ℤ) : ℝ := (π/3)*((i:ℝ)*h)
def test (h : ℝ) (i : ℤ) : ℝ := 2 + 2 * cos (theta h i)
def symbol (w : ℤ → ℝ) (h : ℝ) : ℝ := ∑' j, w j * (1 - cos (theta h j))

theorem range_test (i : ℤ) : 0 ≤ test h i ∧ test h i ≤ 4 := by
  unfold test
  constructor
  · linarith [neg_one_le_cos (theta h i)]
  · linarith [cos_le_one (theta h i)]

theorem on_grid {i : ℤ} (hi : |(i:ℝ)*h| < 1) : 1 ≤ 2 * cos (theta h i) := by
  have lt : |theta h i| ≤ π/3 := by
    rw [theta,abs_mul,abs_of_pos (show 0 < π/3 by positivity)]
    exact mul_le_of_le_one_right (by positivity) hi.le
  have l := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) lt
  rw [cos_abs,cos_pi_div_three] at l
  linarith

theorem test_sum (hw : Summable w) (i : ℤ) :
    Summable (jump (fun _ => w) (fun i j => i+j) (test h) i) := by
  apply summableJump hw (B:=4)
  intro j
  rw [abs_of_nonneg (range_test _).1]
  exact (range_test j).2

theorem test_response (hw : Summable w) (sym : ∀ j, w (-j) = w j) (i : ℤ) :
    A w (test h) i = 2*cos (theta h i)*symbol w h := by
  let f := jump (fun _ : ℤ => w) (fun i j => i+j) (test h) i
  have hf : Summable f := test_sum hw i
  have hg : Summable (fun j => f (-j)) := (Equiv.neg ℤ).summable_iff.mpr hf
  have eq (j : ℤ) : f j + f (-j) =
      (2 * (2*cos (theta h i))) * (w j * (1 - cos (theta h j))) := by
    have plus : theta h (i+j) = theta h i + theta h j := by
      simp only [theta,Int.cast_add]
      ring
    have minus : theta h (i+ -j) = theta h i - theta h j := by
      simp only [theta,Int.cast_add,Int.cast_neg]
      ring
    simp only [f,jump,test,sym,plus,minus,cos_add,cos_sub]
    ring
  have flip : (∑' j : ℤ, f (-j)) = ∑' j, f j := (Equiv.neg ℤ).tsum_eq f
  have e : (∑' j, (f j + f (-j))) = ∑' j, (2 * (2*cos (theta h i))) * (w j * (1 - cos (theta h j))) := tsum_congr eq
  rw [hf.tsum_add hg,flip,tsum_mul_left] at e
  rw [A,op,zero_mul,zero_add,symbol]
  change ∑' j, f j = _
  linarith only [e]


variable {s : Finset ℤ}

theorem error (hs : s.Nonempty) (hgrid : ∀ i, i ∈ s ↔ |(i : ℝ) * h| < 1)
    (hw : Summable w) (hp : ∀ j, 0 ≤ w j) (sym : ∀ j, w (-j) = w j)
    (mode : 1 ≤ symbol w h)
    (u v f : ℤ → ℝ)
    (hu : ∀ i ∈ s, Summable (jump (fun _ => w) (fun i j => i + j) u i))
    (hv : ∀ i ∈ s, Summable (jump (fun _ => w) (fun i j => i + j) v i))
    (hsolve : ∀ i ∈ s, A w v i = f i) (he : ∀ i ∉ s, u i = v i) :
    maxNorm s hs (fun i => u i - v i) ≤ 4 * maxNorm s hs (fun i => A w u i - f i) := by
  have hB (j : ℤ) (hj : j ∈ s) : 1 ≤ A w (test h) j := by
    rw [test_response hw sym]
    exact one_le_mul_of_one_le_of_one_le (on_grid ((hgrid j).mp hj)) mode
  let R := maxNorm s hs (fun i => A w u i - f i)
  have hR (i : ℤ) (hi : i ∈ s) : |A w u i - f i| ≤ R :=
    Finset.le_sup' (fun y => |A w u y - f y|) hi
  obtain ⟨i, hi⟩ := hs
  have hr : 0 ≤ R := (abs_nonneg _).trans (hR i hi)
  have hrestricted (j : ℤ) (hj : j ∈ s) :
      1 ≤ restricted s (fun _ => w) (fun i k => i + k) (fun _ => 0) (test h) j :=
    (hB j hj).trans (op_le_extend hj hw hp (test_sum hw j) (fun i _ => (range_test i).1))
  apply Finset.sup'_le
  refine errorBound (fun _ _ => hw) (fun _ _ => hp) hr
    (fun j hj => by
      have a := on_grid ((hgrid j).mp hj)
      unfold test
      linarith)
    (fun _ _ => (range_test _).2) hrestricted (fun j hj => sub_eq_zero.mpr (he j hj)) ?_
  intro j hj
  rw [op_sub (hu j hj) (hv j hj)]
  change |A w u j - A w v j| ≤ R
  rw [hsolve j hj]
  exact hR j hj

-- claim: N14-t4-1@1
/-- Theorem 4.1, pp. 13–16. A different barrier proves the factor four
using consistency only on cos(πx/3) at the origin. This step takes that
single consistency limit, e.g. from Lemma 3, and nonnegative symmetric
summable rows as inputs. No moment lower bound, barrier assumption,
or given error estimate on the solution is needed. -/
theorem from_consistency {α : ℝ} (ha : 0 < α)
    (W : ℝ → ℤ → ℝ)
    (limit : Tendsto (fun h => symbol (W h) h) (𝓝[>] 0) (𝓝 ((π/3)^α))) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s : Finset ℤ, ∀ hs : s.Nonempty,
      (∀ i, i ∈ s ↔ |(i : ℝ) * h| < 1) →
      Summable (W h) → (∀ j, 0 ≤ W h j) → (∀ j, W h (-j) = W h j) →
      ∀ u v f : ℤ → ℝ,
      (∀ i ∈ s, Summable (jump (fun _ => W h) (fun i j => i + j) u i)) →
      (∀ i ∈ s, Summable (jump (fun _ => W h) (fun i j => i + j) v i)) →
      (∀ i ∈ s, A (W h) v i = f i) → (∀ i ∉ s, u i = v i) →
      maxNorm s hs (fun i => u i - v i) ≤
        4 * maxNorm s hs (fun i => A (W h) u i - f i) := by
  have gt : 1 < (π/3)^α := Real.one_lt_rpow (by linarith [Real.pi_gt_three]) ha
  filter_upwards [limit.eventually (Ioi_mem_nhds gt)] with h mode
  exact fun _ hs grid hw hp sym => error hs grid hw hp sym (le_of_lt mode)

#print axioms from_consistency

end NonLocalLib.Application.N14.Cosine
