module

public import NonLocalLib.Application.S15GreenTail
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · Real signed densities as measures

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), pp. 618–620.
https://doi.org/10.1093/imanum/dry011

A Dirac mass and a signed L¹ density give a genuine signed measure.
An explicit identity checks its integral on continuous fields.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Periodic
open MeasureTheory Set Filter Topology

open UnitAddTorus
open scoped ENNReal

local instance cellHaarTail : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Kernel

variable (k : Kernel d)

lemma measure_test (μ : Measure (Cell d)) [IsFiniteMeasure μ] (f : Field d) :
    μ.toSignedMeasure.Integrable f := by
  change Integrable (⇑f) μ.toSignedMeasure.variation
  rw [Measure.variation_toSignedMeasure]
  exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma density_test {p : Cell d → ℝ} (hp : Integrable p (law d)) (f : Field d) :
    ((law d).withDensityᵥ p).Integrable f := by
  let := isFiniteMeasure_withDensity_ofReal hp.2
  let := isFiniteMeasure_withDensity_ofReal hp.neg.2
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hp]
  exact (measure_test _ f).sub_vectorMeasure (measure_test _ f)

lemma dirac_test (y : Cell d) (r : ℝ) (f : Field d) :
    (VectorMeasure.dirac y r).Integrable f := by
  change Integrable (⇑f) (VectorMeasure.dirac y r).variation
  rw [VectorMeasure.variation_dirac]
  change Integrable (⇑f) (‖r‖₊ • Measure.dirac y)
  exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma density_integral {p : Cell d → ℝ} (hp : Integrable p (law d)) (f : Field d) :
    (∫ᵛ x, f x ∂<•(law d).withDensityᵥ p) = ∫ x, p x * f x ∂law d := by
  let := isFiniteMeasure_withDensity_ofReal hp.2
  let := isFiniteMeasure_withDensity_ofReal hp.neg.2
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hp,
    VectorMeasure.integral_sub_vectorMeasure (measure_test _ f) (measure_test _ f),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  have hneg : Integrable (fun t => -p t) (law d) := hp.neg
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f,
    integral_withDensity_eq_integral_toReal_smul₀ hneg.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  rw [← integral_sub (integrable_test hp.pos_part f) (integrable_test hneg.pos_part f)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← sub_mul]
  congr 1
  rcases le_total 0 (p t) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

def greenMeasure (y : Cell d) : SignedMeasure (Cell d) :=
  VectorMeasure.dirac y k.mass⁻¹ + (law d).withDensityᵥ (k.regular y)

lemma green_integrable (y : Cell d) (f : Field d) : (k.greenMeasure y).Integrable f :=
  (dirac_test y _ f).add_vectorMeasure (density_test (k.regular_integrable y) f)

lemma integrate_green (y : Cell d) (f : Field d) :
    (∫ᵛ x, f x ∂<•k.greenMeasure y) = k.green y f := by
  rw [greenMeasure, VectorMeasure.integral_add_vectorMeasure (dirac_test _ _ f)
    (density_test (k.regular_integrable y) f), VectorMeasure.integral_dirac,
    density_integral (k.regular_integrable y), split]
  change k.mass⁻¹ * f y + _ = _
  rw [div_eq_mul_inv, mul_comm k.mass⁻¹]

#print axioms green_integrable
#print axioms integrate_green

end Kernel
end NonLocalLib.Application.S15.Periodic
