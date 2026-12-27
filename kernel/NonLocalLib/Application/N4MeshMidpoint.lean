module

public import NonLocalLib.Application.N4MeshCompletion
public import NonLocalLib.Application.F1EndpointTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The midpoint transport estimate for unrestricted Haar pairs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open F1.Endpoint F1.Endpoint.Region

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p t a L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


theorem midpoint_map (μ : Measure E) [μ.IsAddHaarMeasure] :
    Measure.map first (μ.prod μ) ≤ ENNReal.ofReal ((2:ℝ)^finrank ℝ E) • (μ.prod μ) := by
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.map_apply first_m hA,smul_apply,smul_eq_mul,
    Measure.prod_apply (hA.preimage first_m),Measure.prod_apply hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  let V := (fun y => (x,y)) ⁻¹' A
  change μ (mid x ⁻¹' V) ≤ ENNReal.ofReal ((2:ℝ)^finrank ℝ E)*μ V
  have hs : AffineMap.homothety x (1/2:ℝ) '' (mid x ⁻¹' V) ⊆ V :=
    image_preimage_subset _ _
  apply le_trans _ (mul_le_mul_right (measure_mono hs) _)
  rw [Measure.addHaar_image_homothety,abs_of_pos (by positivity),← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← mul_pow]
  simp

theorem halve {G H : E × E → ℝ} (hG : Integrable G (μ.prod μ))
    (hH : Integrable H (μ.prod μ)) (hn : ∀ q, 0 ≤ G q) (hc : 0 ≤ C)
    (h : ∀ q, H q ≤ C*(G (first q)+G (first q.swap))) :
    (∫ q, H q ∂μ.prod μ) ≤ C*(2*(2:ℝ)^finrank ℝ E)*(∫ q, G q ∂μ.prod μ) := by
  have h1 := hG.smul_measure (ENNReal.ofReal_ne_top (r := (2:ℝ)^finrank ℝ E))
  have h2 := h1.mono_measure (midpoint_map μ)
  have ht := h2.comp_measurable first_m
  have hb := integral_mono_measure (midpoint_map μ) (Eventually.of_forall hn) h1
  rw [integral_map first_m.aemeasurable h2.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at hb
  have hr := Measure.measurePreserving_swap.integrable_comp_of_integrable ht
  apply (integral_mono hH ((ht.add hr).const_mul C) h).trans
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  have he : (∫ q, ((G ∘ first) ∘ Prod.swap) q ∂μ.prod μ) =
      ∫ q, (G ∘ first) q ∂μ.prod μ := integral_prod_swap _
  rw [integral_add ht hr,he]
  simp only [Function.comp_apply]
  linarith only [mul_le_mul_of_nonneg_left hb hc]

end NonLocalLib.Application.N4.Conforming
