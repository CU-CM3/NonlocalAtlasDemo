module

public import NonLocalLib.Application.E6ContinuePass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Averaging common translations of both endpoints of a jump

The jump density depends only on the difference of its endpoints.
A simultaneous translation preserves the measure, also when its
density is unbounded. Fubini then gives the exact averaged energy.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Density

open E6TimePairing E6Conservation E12Energy Module Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c K B : ℝ} {f w : E → ℝ}
    {G H : Energy (jumps μ σ c)}

omit [Nontrivial E] in
theorem translation {F : E × E → ℝ} (hi : Integrable F (jumps μ σ c)) (y : E) :
    Integrable (fun z => F (z-(y,y))) (jumps μ σ c) ∧
    (∫ z, F (z-(y,y)) ∂jumps μ σ c) = ∫ z, F z ∂jumps μ σ c := by
  let D := fun z : E × E => ENNReal.ofReal (c*radial (exponent E σ) (z.1-z.2))
  have hd : Measurable D := by unfold D radial; fun_prop
  have hf : ∀ᵐ z ∂μ.prod μ, D z < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (z : E × E) : D (z-(y,y)) = D z := by
    simp only [D,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
  let A := fun z => (D z).toReal • F z
  have h : (fun z => (D z).toReal • F (z-(y,y))) = A ∘ (fun z => z-(y,y)) := by
    funext z
    simp only [A,Function.comp_apply,he]
  have hi' : Integrable A (μ.prod μ) := (integrable_withDensity_iff_integrable_smul' hd hf).mp hi
  constructor
  · apply (integrable_withDensity_iff_integrable_smul' hd hf).mpr
    rw [h]
    exact (measurePreserving_sub_right _ _).integrable_comp_of_integrable hi'
  change (∫ z, F (z-(y,y)) ∂(μ.prod μ).withDensity D) = ∫ z, F z ∂(μ.prod μ).withDensity D
  rw [integral_withDensity_eq_integral_toReal_smul hd hf,
    integral_withDensity_eq_integral_toReal_smul hd hf,h]
  exact integral_sub_right_eq_self A _

theorem square {X : Type*} [MeasurableSpace X] {κ : Measure (X × X)}
    {u : X → ℝ} {P : Energy κ} (h : Lift κ u P) :
    Integrable (fun z => inc u z ^ 2) κ ∧ (∫ z, inc u z ^ 2 ∂κ) = ‖P‖^2 := by
  have hi := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable P)).mp (Lp.memLp P)
  have he : (fun z => (P z)^2) =ᵐ[κ] fun z => inc u z ^ 2 :=
    h.rep.mono fun _ hz => congrArg (·^2) hz
  exact ⟨hi.congr he,(integral_congr_ae he.symm).trans (l2_sq P)⟩

def avg (μ : Measure E) (β : ContDiffBump (0:E)) (w : E → ℝ) (z : E × E) :=
  ∫ y, β.normed μ y * (inc w (z-(y,y)))^2 ∂μ

omit [Nontrivial E] in
theorem average (β : ContDiffBump (0:E)) (hw : Lift (jumps μ σ c) w G) :
    Integrable (avg μ β w) (jumps μ σ c) ∧
      (∫ z, avg μ β w z ∂jumps μ σ c) = ‖G‖^2 := by
  let F := fun r : (E × E) × E => β.normed μ r.2 * (inc w (r.1-(r.2,r.2)))^2
  have hF : Measurable F := by
    have hm := hw.meas
    have hb : Measurable (β.normed μ) := β.contDiff_normed (n := 1) |>.continuous.measurable
    unfold F inc
    fun_prop
  obtain ⟨hi,he⟩ := square hw
  have hin (y : E) : Integrable (fun z => F (z,y)) (jumps μ σ c) :=
    (translation hi y).1.const_mul (β.normed μ y)
  have heq (y : E) : (∫ z, F (z,y) ∂jumps μ σ c) = β.normed μ y * ‖G‖^2 := by
    simp only [F,integral_const_mul,(translation hi y).2,he]
  have : SFinite (jumps μ σ c) := by unfold jumps; infer_instance
  have hfi : Integrable F ((jumps μ σ c).prod μ) := by
    rw [integrable_prod_iff' hF.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hin,(β.integrable_normed.mul_const (‖G‖^2)).congr ?_⟩
    refine Eventually.of_forall fun y => ?_
    simp only
    rw [← heq]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    exact (Real.norm_of_nonneg (show 0 ≤ F (z,y) from mul_nonneg (β.nonneg_normed _) (sq_nonneg _))).symm
  refine ⟨hfi.integral_prod_left,?_⟩
  change (∫ z, ∫ y, F (z,y) ∂μ ∂jumps μ σ c) = _
  rw [← integral_prod F hfi,integral_prod_symm F hfi]
  simp only [heq,integral_mul_const,β.integral_normed,one_mul]

#print axioms average

end Density

end NonLocalLib.Application.E6Continue
