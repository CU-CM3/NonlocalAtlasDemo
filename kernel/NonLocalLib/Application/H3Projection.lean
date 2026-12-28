module

public import NonLocalLib.Application.H3FifthTheorem43
import Mathlib.Tactic.Linarith

/-!
# H3 · Spatial projection and dilation

Use the entire continuous dual. Fullness excludes concentration on
any affine hyperplane. The scaling is the marginal scaling of Section 2.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Projection

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open Kinetic Orbit ProbabilityTheory

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {β t : ℝ}

abbrev Freq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def coord (v : Freq E) : E →+ ℝ := v.toLinearMap.toAddMonoidHom

def transpose (R : E ≃L[ℝ] E) : Freq E ≃L[ℝ] Freq E :=
  R.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

structure Motion (P : Measure Ω) (A : Ω → ℝ → E) : Prop extends Increments P A where
  full : ∀ v : Freq E, v ≠ 0 → ∀ a : ℝ, ¬ ∀ᵐ ω ∂P, v (A ω 1) = a
  scales : ∀ r > 0, ∃ R : E ≃L[ℝ] E, ∀ y > 0,
    P.map (fun ω => A ω (r*y)) = P.map (fun ω => R (A ω y))

namespace Motion
variable (h : Motion P A)
include h

omit [IsProbabilityMeasure P] [BorelSpace E] in
theorem dual : DualDilation P A coord := by
  refine ⟨fun v => v.continuous,rfl,?_,?_,?_⟩
  · intro v hv he
    apply hv
    ext x
    exact DFunLike.congr_fun he x
  · intro x
    exact (ContinuousLinearMap.apply ℝ ℝ x).continuous
  intro r hr
  obtain ⟨R,hR⟩ := h.scales r hr
  exact ⟨R,transpose R,hR,fun _ _ => rfl⟩

omit [IsProbabilityMeasure P] in
theorem stretch {r : ℝ} (hr : 0 < r) :
    ∃ R : E ≃L[ℝ] E,
      IdentDistrib (fun ω => A ω r) (fun ω => R (A ω 1)) P P := by
  obtain ⟨R,hR⟩ := h.scales r hr
  refine ⟨R,(h.coordinates r).aemeasurable,
    (R.continuous.measurable.comp (h.coordinates 1)).aemeasurable,?_⟩
  simpa using hR 1 one_pos

theorem contract [SecondCountableTopology E] {s : ℕ → ℝ} {R : ℕ → E ≃L[ℝ] E}
    (hs : Tendsto s atTop (𝓝[>] 0))
    (he : ∀ n, IdentDistrib (fun ω => A ω (s n)) (fun ω => R n (A ω 1)) P P) :
    TendstoInMeasure P (fun n ω => R n (A ω 1)) atTop (fun _ => 0) := by
  have ha : ∀ᵐ ω ∂P, Tendsto (fun n => A ω (s n)) atTop (𝓝 0) := by
    filter_upwards [h.start] with ω hω
    rw [← hω]
    exact ((h.paths ω).isRightContinuous 0).tendsto.comp hs
  have hb := tendstoInMeasure_of_tendsto_ae
    (fun n => (h.coordinates (s n)).aestronglyMeasurable (μ := P))
    (g := fun _ => (0:E)) ha
  refine tendstoInMeasure_iff_norm.mpr fun ε hε =>
    (tendstoInMeasure_iff_norm.mp hb ε hε).congr' (Eventually.of_forall fun n => ?_)
  exact (he n).measure_mem_eq (s := {x : E | ε ≤ ‖x - 0‖})
    (measurableSet_le measurable_const (measurable_id.sub measurable_const).norm)

#print axioms contract
#print axioms dual

end Motion

end NonLocalLib.Application.H3.Projection
