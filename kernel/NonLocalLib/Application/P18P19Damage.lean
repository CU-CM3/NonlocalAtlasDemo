module

public import NonLocalLib.Application.P18P19Crack
public import NonLocalLib.Kernel.ProcessZone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Application.P18P19.BondFlow
open scoped NNReal ENNReal RealInnerProductSpace
open NonLocalLib.Kernel.ProcessZone

/-!
# P18 and P19 · Unstable bonds for the physical radial measures

Recover the budget for the actual unstable fraction from the integral
energy. The normalized neighborhood measure may have an extra length
weight as in the scalar antiplane model.
-/

namespace NonLocalLib.Application.P18P19.BondFlow.Interaction

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {D : Set X}


variable (k : Interaction X V) {p : Profile} {u : Lp V 2 (volume.restrict D)} {r : ℝ}

def failed (u : Lp V 2 (volume.restrict D)) (r : ℝ) : Set (X × X) :=
  {q | r < |k.strain u q.swap|}

private theorem measurableStrain (hD : MeasurableSet D) :
    Measurable (k.strain u) := by
  have h : Measurable (field u) := (Lp.stronglyMeasurable u).measurable.indicator hD
  exact (((k.direction.comp measurable_fst).stronglyMeasurable.inner
    ((h.comp (measurable_snd.add measurable_fst)).sub (h.comp measurable_snd)).stronglyMeasurable).measurable).div
      measurable_fst.norm.sqrt

theorem measurableFailed (hD : MeasurableSet D) : MeasurableSet (k.failed u r) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((k.measurableStrain (u := u) hD).comp measurable_swap))

/-- Integrated fraction estimate for a normalized measure ν dominated
by a scalar multiple of the bond measure. -/
theorem damage (hD : MeasurableSet D) (w : Envelope p)
    {ν : Measure X} {α C c : ℝ} (ha : 0 ≤ α) (hν : ν ≤ ENNReal.ofReal α • k.m)
    (hc : 0 < c) (floor : ∀ a : ℝ, r < |a| → c ≤ p.value a)
    (he : (∫ q, p.value (k.strain u q) ∂k.measure D) ≤ C) :
    (∫⁻ x in D, active ν (k.failed u r) x) ≤ ENNReal.ofReal (α * (C / c)) := by
  let := k.sfinite
  let f (q : X × X) := p.value (k.strain u q)
  have h := (k.estimate hD D u).1
  have cont : Continuous p.value := continuous_iff_continuousAt.mpr
    (fun z => (p.derivative z).continuousAt)
  have m : Measurable f := cont.measurable.comp (k.measurableStrain hD)
  have j := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have i : Integrable f (k.measure D) := by
    apply (j.const_mul w.A).mono' m.aestronglyMeasurable
    refine .of_forall fun q => ?_
    rw [Real.norm_of_nonneg (p.nonneg _)]
    exact w.tangent _
  have H : (∫⁻ x in D, ∫⁻ z, ENNReal.ofReal (f (z,x)) ∂k.m) ≤ ENNReal.ofReal C := by
    have hle := ENNReal.ofReal_le_ofReal he
    rw [ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => p.nonneg _)] at hle
    rwa [← lintegral_prod_symm (fun q => ENNReal.ofReal (f q)) m.ennreal_ofReal.aemeasurable]
  have hA : MeasurableSet (k.failed u r) := k.measurableFailed hD
  have b := active_budget hA hc (.of_forall fun x => .of_forall fun z hz =>
    ENNReal.ofReal_le_ofReal (floor (k.strain u (z,x)) hz)) H
  rw [ENNReal.ofReal_mul ha]
  refine le_trans ?_ (mul_le_mul_right b (ENNReal.ofReal α))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  have h' := hν (Prod.mk x ⁻¹' k.failed u r)
  rw [smul_apply, smul_eq_mul] at h'
  exact h'

end NonLocalLib.Application.P18P19.BondFlow.Interaction

end
