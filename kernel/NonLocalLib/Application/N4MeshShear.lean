module

public import NonLocalLib.Application.N4MeshCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation formula for the Gagliardo integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


def shear (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] : (E × E) ≃ᵐ (E × E) where
  toFun q := (q.1+q.2,q.2)
  invFun q := (q.1-q.2,q.2)
  left_inv q := by simp
  right_inv q := by simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

theorem shear_preserving (μ : Measure E) [μ.IsAddHaarMeasure] :
    MeasurePreserving (shear E) (μ.prod μ) (μ.prod μ) :=
  Measure.measurePreserving_swap.comp
    ((measurePreserving_prod_add_right μ μ).comp Measure.measurePreserving_swap)

def shift (μ : Measure E) (u : E → ℝ) (z : E) :=
  ∫ x, (u (z+x)-u x)^2 ∂μ

def sectionCost (s : ℝ) (u : E → ℝ) (q : E × E) :=
  radial (exponent E (2*s)) q.1 * (u (q.1+q.2)-u q.2)^2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shift_sq (hu : MemLp u 2 μ) (z : E) :
    Integrable (fun x => (u (z+x)-u x)^2) μ :=
  ((hu.comp_measurePreserving (measurePreserving_add_left μ z)).sub hu).integrable_sq

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem shift_pos (μ : Measure E) (u : E → ℝ) (z : E) : 0 ≤ shift μ u z :=
  integral_nonneg fun _ => sq_nonneg _

theorem shift_meas (μ : Measure E) [μ.IsAddHaarMeasure] (hu : Measurable u) :
    Measurable (shift μ u) := by
  have hm : Measurable (fun q : E × E => (u (q.1+q.2)-u q.2)^2) := by fun_prop
  exact (StronglyMeasurable.integral_prod_right
    (f := fun z x => (u (z+x)-u x)^2) hm.stronglyMeasurable).measurable

theorem translated (hu : Measurable u) (s : ℝ) (μ : Measure E) [μ.IsAddHaarMeasure] :
    (MemLp (inc u) 2 (pairs μ s) ↔ Integrable (sectionCost s u) (μ.prod μ)) ∧
    (∫ q, inc u q ^ 2 ∂pairs μ s) = ∫ q, sectionCost s u q ∂μ.prod μ := by
  let D := fun q : E × E =>
    ENNReal.ofReal (1 * radial (exponent E (2*s)) (q.1-q.2))
  let F := fun q => (D q).toReal • (inc u q)^2
  have hd : Measurable D := by unfold D radial;fun_prop
  have hf : ∀ᵐ q ∂μ.prod μ, D q < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : F ∘ shear E = sectionCost s u := by
    ext q
    change (D (q.1+q.2,q.2)).toReal • (u (q.1+q.2)-u q.2)^2 = _
    unfold D sectionCost
    rw [add_sub_cancel_right,one_mul,ENNReal.toReal_ofReal (rad_nn _ _),smul_eq_mul]
  have hm : Measurable (inc u) := by unfold inc;fun_prop
  constructor
  · rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,← he,
      (shear_preserving μ).integrable_comp_emb (shear E).measurableEmbedding]
    exact integrable_withDensity_iff_integrable_smul' hd hf
  rw [← he,Function.comp_def,(shear_preserving μ).integral_comp (shear E).measurableEmbedding]
  exact integral_withDensity_eq_integral_toReal_smul hd hf _

end NonLocalLib.Application.N4.Conforming
