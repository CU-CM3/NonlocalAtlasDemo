module

public import NonLocalLib.Application.G8MinimumCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An anchored Poincaré inequality for the H¹ graph closure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem compare {v : E → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x^2 ∂μ) ≤ 2 * (∫ x, v x^2 ∂μ) + 2 * ∫ x, (u x - v x)^2 ∂μ := by
  have h : Integrable (fun x => (u x - v x)^2) μ := (hu.sub hv).integrable_sq
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hv.integrable_sq.const_mul _) (h.const_mul _)]
  apply integral_mono hu.integrable_sq ((hv.integrable_sq.const_mul _).add (h.const_mul _))
  intro x
  change u x^2 ≤ 2*v x^2 + 2*(u x - v x)^2
  nlinarith [sq_nonneg (u x - 2*v x)]

variable {B : Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem anchored (hs : B ⊆ Ω) (hc : control μ Ω B Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u G, H1 μ Ω u G →
      (∫ x in Ω, u x ^ 2 ∂μ) ≤ L *
        ((∫ x in B, u x ^ 2 ∂μ) + ∫ x in Ω, ‖G x‖^2 ∂μ) := by
  obtain ⟨L,hL,H⟩ := hc
  refine ⟨4*L,by positivity,?_⟩
  intro u G h
  obtain ⟨f,hf,hu,hg,ht,hw⟩ := h.approx
  let a := ∫ x in B, u x ^ 2 ∂μ
  let b := ∫ x in Ω, ‖G x‖^2 ∂μ
  have hlim := (((ht.const_add a).add (hw.const_add b)).const_mul (4*L)).add
    (ht.const_mul 2)
  rw [add_zero,add_zero,mul_zero,add_zero] at hlim
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun n => ?_
  have hi : IntegrableOn (fun x => (f n x-u x)^2) Ω μ :=
    ((hu n).sub h.value).integrable_sq
  have he := setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    hs.eventuallySubset
  have hm := compare (μ := μ.restrict B) (restrict_square (hu n) hs) (restrict_square h.value hs)
  simp_rw [show ∀ x, (f n x-u x)^2 = (u x-f n x)^2 from fun _ => by ring] at he hm
  have hd := grad_control (f := f n) (Subset.rfl : Ω ⊆ Ω) h.grad (hg n)
  have hC := H _ (hf n)
  unfold budget at hC
  have hF := compare (μ := μ.restrict Ω) h.value (hu n)
  dsimp only [a,b]
  linarith [mul_le_mul_of_nonneg_left hm hL,mul_le_mul_of_nonneg_left hd hL,
    mul_le_mul_of_nonneg_left he hL]

end NonLocalLib.Application.G8.Balls.Variational
