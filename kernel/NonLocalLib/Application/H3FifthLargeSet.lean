module

public import NonLocalLib.Application.H3FifthOverlap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Uniform matrix-control outside a single exceptional set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Variation
open Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}

theorem Pointwise.uniform [SecondCountableTopology (E →L[ℝ] E)] (h : Pointwise B K)
    (hd : 0 < d) (ha : 0 < a) (L : ℝ) :
    ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal (d/4) ∧
      ∀ᶠ m : ℕ in atTop, ∀ t ∈ Icc (1:ℝ) L, t ∉ S → ‖atScale B m t - K t‖ < a := by
  let _ := borel (E →L[ℝ] E)
  have : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  have hm : Measurable (fun r => (B r).toContinuousLinearMap) := h.meas
  let K' (t : ℝ) := K (max t 1)
  have hk : Continuous K' := h.continuous.comp_continuous
    (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
  have hf (m : ℕ) : Measurable (fun t => edist (atScale B m t) (K' t)) := by
    have hp : Continuous (fun T : E →L[ℝ] E => T.comp (B m).symm.toContinuousLinearMap) :=
      by fun_prop
    exact (hp.measurable.comp (hm.comp (measurable_id.mul measurable_const))).edist hk.measurable
  have ht : ∀ᵐ t : ℝ ∂volume, t ∈ Icc (1:ℝ) L →
      Tendsto (fun m => atScale B m t) atTop (𝓝 (K' t)) := by
    refine Eventually.of_forall fun t h₁ => ?_
    rw [show K' t = K t from congrArg K (max_eq_left h₁.1)]
    exact h.convergence t h₁.1
  obtain ⟨S,_,_,hs,hu⟩ := tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist
    hf measurableSet_Icc (measure_Icc_lt_top.ne) ht (ENNReal.ofReal_pos.mpr (by positivity : 0 < d/4))
  refine ⟨S,hs,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu a ha] with m hm'
  intro t h₁ h₂
  have hb := hm' t ⟨h₁,h₂⟩
  rwa [show K' t = K t from congrArg K (max_eq_left h₁.1),dist_comm,dist_eq_norm] at hb

#print axioms Pointwise.uniform

end Variation

end NonLocalLib.Application.H3Fifth
