module

public import NonLocalLib.Application.N14BarrierIntegral
public import NonLocalLib.Application.N14
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · Exterior Dirichlet barrier on the unit interval

Here the barrier is extended by zero, including across the discontinuity
at the boundary. Its full row is bounded from below by the mass of all
the shrinking cells. The sum is over both signs and all distances.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open NonLocalLib.Kernel.DiscreteComparison
open Filter Topology

variable {s : Finset ℤ} {h a : ℝ} {i : ℤ}

theorem extend_le (s : Finset ℤ) (h : ℝ) (i : ℤ) :
    extend s (barrier h) i ≤ cap ((i:ℝ)*h) := by
  unfold extend
  split
  · exact le_rfl
  · exact cap_nonneg _

theorem paired_barrier (hs : ∀ j, j ∈ s ↔ |(j:ℝ)*h| < 1) (hi : i ∈ s) (n : ℕ) :
    wall ((n:ℝ)*h) ≤
      2 * extend s (barrier h) i - extend s (barrier h) (i+n) - extend s (barrier h) (i-n) := by
  have hx := (hs i).mp hi
  have he : extend s (barrier h) i = cap ((i:ℝ)*h) := by
    rw [extend, ite_eq_left hi]; rfl
  rw [he, wall]
  split
  next h₀ =>
    have h₁ : i + (n:ℤ) ∉ s := by
      rw [hs, not_lt, Int.cast_add, Int.cast_natCast, add_mul]
      exact le_trans (by linarith [(abs_lt.mp hx).1]) (le_abs_self _)
    have h₂ : i - (n:ℤ) ∉ s := by
      rw [hs, not_lt, Int.cast_sub, Int.cast_natCast, sub_mul]
      exact le_trans (by linarith [(abs_lt.mp hx).2]) (neg_le_abs _)
    rw [extend, ite_eq_right h₁, extend, ite_eq_right h₂]
    linarith [cap_interior hx, min_le_right (((n:ℝ)*h)^2) (1:ℝ)]
  next =>
    have h₁ := extend_le s h (i+n)
    have h₂ := extend_le s h (i-n)
    rw [Int.cast_add, Int.cast_natCast, add_mul] at h₁
    rw [Int.cast_sub, Int.cast_natCast, sub_mul] at h₂
    linarith [cap_pair hx ((n:ℝ)*h)]

def row (q : Bool) (a h : ℝ) : ℤ → J → ℝ := fun _ => weight q a h

def paired (q : Bool) (a h : ℝ) (u : ℤ → ℝ) (i : ℤ) (k : ℕ) (b : Bool) :=
  factor a * h * sample q a h k b *
    (2*u i - u (i+index k b) - u (i-index k b))

def block (q : Bool) (a h : ℝ) (u : ℤ → ℝ) (i : ℤ) (k : ℕ) :=
  paired q a h u i k true + paired q a h u i k false

theorem paired_bound (q b : Bool) (ha : 0 < a) (hb : a < 2) (hh : 0 < h)
    (hs : ∀ j, j ∈ s ↔ |(j:ℝ)*h| < 1) (hi : i ∈ s) (k : ℕ) :
    factor a * h * value q a h k b ≤ paired q a h (extend s (barrier h)) i k b := by
  have h₀ := mul_nonneg (mul_pos (factor_pos ha hb) hh).le (sample_nonneg q ha hb hh k b)
  rw [value, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (paired_barrier hs hi (index k b)) h₀

theorem block_eq (q : Bool) (a h : ℝ) (u : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    (∑' z : Bool × Bool, jump (row q a h) shift u i (k,z)) = block q a h u i k := by
  simp only [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
    jump, row, shift, weight, block, paired, Bool.false_eq_true, ↓reduceIte]
  ring

theorem row_to_blocks (q : Bool) (a h : ℝ) (u : ℤ → ℝ) (i : ℤ)
    (hu : Summable (jump (row q a h) shift u i)) :
    HasSum (block q a h u i) (op (row q a h) shift (fun _ => 0) u i) := by
  rw [op, zero_mul, zero_add]
  apply hu.hasSum.prod_fiberwise
  intro k
  rw [← block_eq]
  exact (hasSum_fintype _).summable.hasSum

-- claim: N14-t4-1@2
/-- Lemma 5, pp. 13–14. Both full infinite rows of the paper satisfy
the claimed unit barrier inequality for sufficiently small mesh spacing.
The lower bound includes the two-sided exterior contribution. -/
theorem barrier_for_rule (q : Bool) (ha : 0 < a) (hb : a < 2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s : Finset ℤ, (∀ j, j ∈ s ↔ |(j:ℝ)*h| < 1) →
    ∀ i ∈ s, 1 ≤ restricted s (row q a h) shift (fun _ => 0) (barrier h) i := by
  filter_upwards [self_mem_nhdsWithin, eventual_barrier q ha hb] with h hh hm
  have hh' : 0 < h := hh
  intro s hs i hi
  have hu : Summable (jump (row q a h) shift (extend s (barrier h)) i) :=
    summableExtend (x := i) (w := row q a h) (next := shift)
      (weight_sum q ha hb hh') (barrier h) s
  have hr := row_to_blocks q a h _ i hu
  refine hm.le.trans ?_
  unfold restricted
  rw [← hr.tsum_eq]
  refine Summable.tsum_le_tsum ?_ ((height_sum q ha hb hh').mul_right (2*h)) hr.summable
  intro k
  rw [height, block]
  refine le_trans (le_of_eq ?_) (add_le_add (paired_bound q true ha hb hh' hs hi k)
    (paired_bound q false ha hb hh' hs hi k))
  ring

#print axioms barrier_for_rule

end NonLocalLib.Application.N14.Quadrature
