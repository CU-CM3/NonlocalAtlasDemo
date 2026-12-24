module

public import NonLocalLib.Kernel.Quadrature
import Mathlib.Tactic.Ring

/-!
# Opposite pairs and moment correction in one dimension

A weight is attached to a pair at offsets `z` and `-z`. The sign convention
approximates the negative second derivative. All estimates are local to the
sampled pairs. There is no assumption that the underlying grid is uniform.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Kernel.Moments

open Quadrature

variable {ι : Type*}

/-- The moment of the listed offsets, before duplicating them by reflection. -/
def moment (n : ℕ) (s : Finset ι) (w t : ι → ℝ) : ℝ :=
  eval s w fun i => t i ^ n

/-- A symmetric pair in the sign convention for the negative Laplacian. -/
def pair (f : ℝ → ℝ) (x z : ℝ) : ℝ := 2 * f x - f (x + z) - f (x - z)

def stencil (s : Finset ι) (w t : ι → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  eval s w fun i => pair f x (t i)

/-- Divide by the discrete second moment. Every theorem about a corrected
value requires a nonvanishing moment or proves that condition separately. -/
def normalized (s : Finset ι) (w t : ι → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  stencil s w t f x / moment 2 s w t

variable (s : Finset ι) (w t : ι → ℝ) (f : ℝ → ℝ) (x : ℝ)

theorem second_pos (hw : ∀ i ∈ s, 0 ≤ w i)
    (hactive : ∃ i ∈ s, 0 < w i ∧ t i ≠ 0) : 0 < moment 2 s w t := by
  obtain ⟨i, hi, hwi, hti⟩ := hactive
  exact Finset.sum_pos' (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))
    ⟨i, hi, mul_pos hwi (sq_pos_of_ne_zero hti)⟩

theorem eval_power (n : ℕ) (a : ℝ) :
    eval s w (fun i => a * t i ^ n) = moment n s w t * a := by
  rw [moment, eval, eval, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The uncorrected operator on data with an exact second difference. -/
theorem stencil_exact {v : ℝ} (hp : ∀ i ∈ s, pair f x (t i) = v * t i ^ 2) :
    stencil s w t f x = moment 2 s w t * v := by
  rw [← eval_power]
  exact Finset.sum_congr rfl fun i hi => congrArg (w i * ·) (hp i hi)

theorem normalized_exact {v : ℝ} (hm : moment 2 s w t ≠ 0)
    (hp : ∀ i ∈ s, pair f x (t i) = v * t i ^ 2) :
    normalized s w t f x = v := by
  rw [normalized, stencil_exact s w t f x hp, mul_div_cancel_left₀ _ hm]

/-- Opposite pairs also cancel the cubic term of a local Taylor polynomial. -/
theorem normalized_cubic (a b c d : ℝ) (hm : moment 2 s w t ≠ 0) :
    normalized s w t (fun y => a * y ^ 3 + b * y ^ 2 + c * y + d) x =
      -(6 * a * x + 2 * b) := by
  apply normalized_exact s w t _ x hm
  intro i _
  dsimp [pair]
  ring

/-- A signed rule pays the ratio of the absolute second moment to the absolute
value of its signed second moment. The reference values `p` can come from any
exact calculation, including a Taylor polynomial with several terms. -/
theorem normalized_compare (p : ι → ℝ) {v ε : ℝ} (hm : moment 2 s w t ≠ 0)
    (hexact : eval s w p = moment 2 s w t * v)
    (h : ∀ i ∈ s, |pair f x (t i) - p i| ≤ ε * t i ^ 2) :
    |normalized s w t f x - v| ≤ ε * moment 2 s (fun i => |w i|) t / |moment 2 s w t| := by
  rw [normalized, div_sub' hm, ← hexact, stencil, eval_sub, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine (abs_eval_le s w _ (fun i => ε * t i ^ 2) h).trans_eq ?_
  rw [moment, eval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- For a nonnegative rule, moment correction preserves a relative bound on
the local pair remainder with constant one. -/
theorem normalized_compare_nonneg (p : ι → ℝ) {v ε : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < moment 2 s w t)
    (hexact : eval s w p = moment 2 s w t * v)
    (h : ∀ i ∈ s, |pair f x (t i) - p i| ≤ ε * t i ^ 2) :
    |normalized s w t f x - v| ≤ ε := by
  have habs : moment 2 s (fun i => |w i|) t = moment 2 s w t :=
    Finset.sum_congr rfl fun i hi => congrArg (· * t i ^ 2) (abs_of_nonneg (hw i hi))
  refine (normalized_compare s w t f x p hm.ne' hexact h).trans_eq ?_
  rw [habs, abs_of_pos hm, mul_div_cancel_right₀ _ hm.ne']

/-- A fourth-order bound on an individual pair implies a second-order error
for the normalized stencil, uniformly in the number and placement of pairs. -/
theorem normalized_rate {δ K v : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : 0 < moment 2 s w t) (ht : ∀ i ∈ s, |t i| ≤ δ) (hK : 0 ≤ K)
    (h : ∀ z, |z| ≤ δ → |pair f x z - v * z ^ 2| ≤ K * z ^ 4) :
    |normalized s w t f x - v| ≤ K * δ ^ 2 := by
  apply normalized_compare_nonneg s w t f x _ hw hm (eval_power s w t 2 v)
  intro i hi
  have hs := sq_le_sq.mpr ((ht i hi).trans (le_abs_self _))
  refine (h _ (ht i hi)).trans ?_
  calc
    K * t i ^ 4 = K * t i ^ 2 * t i ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK) (sq_nonneg _)

/-- Retain the fourth moment to identify the leading error coefficient.
The sixth-order remainder is bounded independently of the node count. -/
theorem normalized_expansion {δ K v a : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : 0 < moment 2 s w t) (ht : ∀ i ∈ s, |t i| ≤ δ) (hK : 0 ≤ K)
    (h : ∀ z, |z| ≤ δ → |pair f x z - (v * z ^ 2 + a * z ^ 4)| ≤ K * z ^ 6) :
    |normalized s w t f x - (v + a * (moment 4 s w t / moment 2 s w t))| ≤ K * δ ^ 4 := by
  let p := fun i => v * t i ^ 2 + a * t i ^ 4
  have hexact : eval s w p =
      moment 2 s w t * (v + a * (moment 4 s w t / moment 2 s w t)) := by
    have hp : eval s w p =
        eval s w (fun i => v * t i ^ 2) + eval s w (fun i => a * t i ^ 4) := by
      simp only [eval, p, mul_add, Finset.sum_add_distrib]
    rw [hp, eval_power, eval_power, mul_add, mul_left_comm (moment 2 s w t) a,
      mul_div_cancel₀ _ hm.ne', mul_comm a]
  apply normalized_compare_nonneg s w t f x p hw hm hexact
  intro i hi
  have hs := sq_le_sq.mpr ((ht i hi).trans (le_abs_self _))
  have ht4 : t i ^ 4 ≤ δ ^ 4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hs 2
  refine (h _ (ht i hi)).trans ?_
  calc
    K * t i ^ 6 = K * t i ^ 4 * t i ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht4 hK) (sq_nonneg _)

end NonLocalLib.Kernel.Moments
