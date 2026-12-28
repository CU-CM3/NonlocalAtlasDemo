module

public import NonLocalLib.Application.I6FifthJoin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform rounded maxima converge in L² on finite measures
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem sup_limit (u v : Lp ℝ 2 μ) {w : ℕ → Lp ℝ 2 μ} {δ : ℕ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ n, ∀ᵐ x ∂μ, |w n x - max (u x) (v x)| ≤ δ n) :
    Tendsto w atTop (𝓝 (u ⊔ v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h (n : ℕ) : ‖w n - (u ⊔ v)‖ ≤ Real.sqrt (μ.real univ * (δ n)^2) := by
    let z := w n - (u ⊔ v)
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    apply (integral_mono_ae hi (integrable_const ((δ n)^2)) ?_).trans_eq
    · rw [integral_const,smul_eq_mul]
    filter_upwards [he n,Lp.coeFn_sub (w n) (u ⊔ v),Lp.coeFn_sup u v] with x hx hs ht
    change ‖(w n - (u ⊔ v)) x‖^2 ≤ _
    rw [hs,Pi.sub_apply,ht,Pi.sup_apply,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  refine squeeze_zero (fun n => norm_nonneg _) h ?_
  simpa using (tendsto_const_nhds (x := μ.real univ) |>.mul (hd.pow 2)).sqrt

theorem rounded_limit (u v : Lp ℝ 2 μ) {w : ℕ → Lp ℝ 2 μ} {δ : ℕ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ n, 0 < δ n)
    (he : ∀ n, ∀ᵐ x ∂μ, w n x = larger (δ n) (u x) (v x)) :
    Tendsto w atTop (𝓝 (u ⊔ v)) := by
  apply sup_limit u v hd
  intro n
  filter_upwards [he n] with x hx
  rw [hx]
  exact (larger_bounds (hp n) _ _).2.2

#print axioms rounded_limit

end NonLocalLib.Application.I6.Graded.Fifth
