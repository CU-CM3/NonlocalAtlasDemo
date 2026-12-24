module

public import NonLocalLib.Application.E6EulerFlow
public import NonLocalLib.Application.E6BoundedTest
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The fractional pairing for a smooth test

Use the shear (h,x) ↦ (h+x,x) to read a jump-form inner
product as an integral of translated differences. At fixed h, Haar
invariance moves both differences onto the test function.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerSpatial
open Set MeasureTheory Filter Real Module E5Tests E6StepMoment E6StepCut E6StepRows
open E6Coercivity E6Dissipation E12Energy E6Conservation E6MildTests
open NonLocalLib.Kernel ImplicitFlow
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} {u φ : E → ℝ} {m b σ c p J h B : ℝ}
    {G W : Energy (jumps μ σ c)}

def formC (u φ : E → ℝ) (σ c : ℝ) (z : E × E) := c * form σ u φ z

theorem pairing (hc : 0 < c) (hg : Lift (jumps μ σ c) u G)
    (hw : Lift (jumps μ σ c) φ W) :
    Integrable (formC u φ σ c) (μ.prod μ) ∧ ⟪G,W⟫ = ∫ z, formC u φ σ c z ∂μ.prod μ := by
  let D := fun z : E × E => ENNReal.ofReal (c * kernel σ z)
  let w := fun z => inc u z * inc φ z
  have hD : Measurable D := by unfold D kernel radial; fun_prop
  have hD' : ∀ᵐ z ∂μ.prod μ, D z < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun z => ⟪G z,W z⟫) =ᵐ[jumps μ σ c] w := by
    filter_upwards [hg.rep,hw.rep] with z hz hz'
    rw [Real.inner_apply,hz,hz']
  have hi : Integrable w ((μ.prod μ).withDensity D) :=
    (L2.integrable_inner (𝕜 := ℝ) G W).congr he
  have hw' : (fun z => (D z).toReal • w z) = formC u φ σ c := by
    funext z
    unfold D w formC inc form
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (show 0 ≤ kernel σ z from rad_nn _ _)),
      smul_eq_mul]
    ring
  constructor
  · rw [← hw']
    exact (integrable_withDensity_iff_integrable_smul' hD hD').mp hi
  rw [L2.inner_def,integral_congr_ae he]
  change (∫ z, w z ∂(μ.prod μ).withDensity D) = _
  rw [integral_withDensity_eq_integral_toReal_smul hD hD',hw']

variable [μ.IsAddHaarMeasure]

theorem translate (hc : 0 < c) (hg : Lift (jumps μ σ c) u G)
    (hw : Lift (jumps μ σ c) φ W) :
    ⟪G,W⟫ = ∫ h, c * radial (exponent E σ) h *
      ∫ x, (u (x+h)-u x)*(φ (x+h)-φ x) ∂μ ∂μ := by
  obtain ⟨hi,he⟩ := pairing hc hg hw
  let T := fun z : E × E => (z.1+z.2,z.2)
  have hT : MeasurePreserving T (μ.prod μ) (μ.prod μ) :=
    measurePreserving_add_prod μ μ
  have hm : Measurable (formC u φ σ c) := by
    have h₁ := hg.meas
    have h₂ := hw.meas
    unfold formC form kernel radial
    fun_prop
  have hv : Integrable ((formC u φ σ c) ∘ T) (μ.prod μ) := by
    apply (integrable_map_measure hm.aestronglyMeasurable hT.measurable.aemeasurable).mp
    rwa [hT.map_eq]
  have he' := integral_map hT.measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := Measure.map T (μ.prod μ)))
  rw [hT.map_eq] at he'
  rw [he,he']
  change (∫ z, ((formC u φ σ c) ∘ T) z ∂μ.prod μ) = _
  rw [integral_prod _ hv]
  apply integral_congr_ae
  exact Eventually.of_forall fun h => by
    simp only [Function.comp_apply]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [T,formC,form,kernel,exponent,add_sub_cancel_right]
      rw [add_comm h x]
      ring

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem both (hφ : Integrable φ μ) (hu : Measurable u) (hb : Cap μ u B) (h : E) :
    (∫ x, (u (x+h)-u x)*(φ (x+h)-φ x) ∂μ) =
      ∫ x, u x * second φ x h ∂μ := by
  have hi (g : E → ℝ) (hg : Integrable g μ) : Integrable (fun x => u x*g x) μ := by
    simp only [mul_comm (u _)]
    apply hg.mul_bdd hu.aestronglyMeasurable (c := B)
    simpa only [Real.norm_eq_abs] using (show ∀ᵐ x ∂μ, |u x| ≤ B from hb)
  let A := fun x => u x*(φ x-φ (x-h))
  let D := fun x => u x*(φ (x+h)-φ x)
  have hA : Integrable A μ := hi _ (hφ.sub (hφ.comp_sub_right h))
  have hD : Integrable D μ := hi _ ((hφ.comp_add_right h).sub hφ)
  have he : (fun x => (u (x+h)-u x)*(φ (x+h)-φ x)) = fun x => A (x+h)-D x := by
    funext x
    rw [sub_mul]
    simp only [A,D,add_sub_cancel_right]
  rw [he,integral_sub (hA.comp_add_right h) hD,integral_add_right_eq_self,
    ← integral_sub hA hD]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by unfold A D second; ring

#print axioms translate
#print axioms both

end NonLocalLib.Application.E6EulerSpatial
