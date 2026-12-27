module

public import NonLocalLib.Application.E6ChamberPointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From an integral defect to L¹ convergence for signed states
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open E6Continue E6Continue.Spectral E6Continue.Spectral.Variation
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open E6EulerDefect (loss nn)
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {m B : ℝ} {M : ℕ → ℝ}

variable [IsFiniteMeasure ν] {f : bounded ν} {F : ℕ → bounded ν}

theorem loss_eq (hm : 0 < m) (u f : bounded ν) :
    Integrable (loss m u.val f.val) ν ∧
    (∫ x, loss m u.val f.val x ∂ν) = ⟪data u - data f,state hm u - state hm f⟫ := by
  have he : loss m u.val f.val =ᵐ[ν] fun x =>
      ⟪(data u - data f) x,(state hm u - state hm f) x⟫ := by
    filter_upwards [Lp.coeFn_sub (data u) (data f),Lp.coeFn_sub (state hm u) (state hm f),
      data_ae u,data_ae f,state_ae hm u,state_ae hm f] with x hx hy hu hf hu' hf'
    rw [Real.inner_apply,hx,hy,Pi.sub_apply,Pi.sub_apply,hu,hf,hu',hf',loss]
  rw [L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr he.symm,integral_congr_ae he⟩

theorem defect_strong (hm : 0 < m) (hp : ∀ n, 0 < M n) (hM : Tendsto M atTop (𝓝 m))
    (hu : ∀ n, Cap ν (F n).val B) (hf : Cap ν f.val B)
    (hi : ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ⟪data (F n) - data f,state (hp n) (F n) - state (hp n) f⟫ < ε) :
    Tendsto (fun n => (F n).val) atTop (𝓝 f.val) := by
  have ht : Tendsto (fun n => ∫ x, loss (M n) (F n).val f.val x ∂ν) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hi ε hε] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (nn (hp n) _ _)),
      (loss_eq (hp n) (F n) f).2]
    exact hn
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨k,hk⟩ := subsequence (u := fun n => (F (j n)).val) (f := f.val)
    hm (fun n => hp (j n)) (hM.comp hj)
    (fun n => (loss_eq (hp (j n)) _ _).1) (ht.comp hj)
  let v := fun n => (F (j (k n))).val
  refine ⟨k,?_⟩
  have hc : Tendsto (fun n => ∫ x, |v n x - f.val x| ∂ν) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B+B)
      (fun n => by simpa only [Pi.sub_apply,Real.norm_eq_abs] using
        ((Lp.aestronglyMeasurable (v n)).sub (Lp.aestronglyMeasurable f.val)).norm)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hu (j (k n)),hf] with x hx hy
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add hx hy)
    filter_upwards [hk] with x hx
    simpa only [sub_self,abs_zero] using (hx.sub_const (f.val x)).abs
  rw [integral_zero] at hc
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact hc.congr' (Eventually.of_forall fun n => (E6EulerComparison.dist_eq _ _).symm)

end NonLocalLib.Application.E6Cylinder.Trajectories
