module

public import NonLocalLib.Application.B7FlowContractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Strong convergence to the identity for pivot regularization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}


omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [CompleteSpace H] in
theorem extend_limit {F : V → H} {S : ℕ → H →L[ℝ] H}
    (hl : ∀ n x, ‖S n x‖ ≤ ‖x‖)
    (ht : ∀ v, Tendsto (fun n => S n (F v)) atTop (𝓝 (F v)))
    {x : H} (hx : x ∈ closure (range F)) : Tendsto (fun n => S n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (ht v) (ε/3) (by positivity)] with n hn
  have hb : dist (S n x) (S n (F v)) ≤ dist x (F v) := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hl _ _
  linarith [dist_triangle (S n x) (S n (F v)) x,dist_triangle (S n (F v)) (F v) x,dist_comm x (F v)]

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
theorem squeeze_tiny {s : ℕ → V} {x : V} (a : ℝ)
    (h : ∀ n, ‖s n - x‖^2 ≤ tiny n * a) : Tendsto s atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le (h n)) ?_
  simpa using (tiny_tends.mul_const a).sqrt

theorem smoothH_tendsto (J : V →L[ℝ] H) {x : H} (hx : x ∈ closure (range J)) :
    Tendsto (fun n => smoothH J n x) atTop (𝓝 x) := by
  exact extend_limit (fun n y => (regular_bound J n y).1)
    (fun v => squeeze_tiny (‖v‖^2) (fun n => image_bound J n v)) hx

theorem adj_dense (hj : Function.Injective J) (v : V) :
    v ∈ closure (range (adjoint J)) := by
  change v ∈ closure ((LinearMap.range (adjoint J).toLinearMap : Set V))
  rw [← Submodule.topologicalClosure_coe,← orthogonal_ker,LinearMap.ker_eq_bot.mpr hj]
  simp

theorem smooth_tendsto (hj : Function.Injective J) (v : V) :
    Tendsto (fun n => smooth J n v) atTop (𝓝 v) := by
  refine extend_limit (smooth_le J) (fun x => squeeze_tiny (‖x‖^2) fun n => ?_) (adj_dense hj v)
  have h := smooth_eq J n (adjoint J x)
  have he : smooth J n (adjoint J x) - adjoint J x = -(tiny n • resolvent J n (adjoint J x)) := by
    rw [eq_sub_iff_add_eq.mpr h]; abel
  rw [he,norm_neg,norm_smul,Real.norm_of_nonneg (tiny_pos n).le,mul_pow,sq (tiny n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (regular_bound J n x).2 (tiny_pos n).le

#print axioms smooth_tendsto

end NonLocalLib.Application.B7.Flow
