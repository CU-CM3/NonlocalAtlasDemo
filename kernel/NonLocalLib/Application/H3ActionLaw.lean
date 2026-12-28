module

public import NonLocalLib.Application.H3BoundedTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Semigroup action without frequency restrictions

Push the independent pair forward to its product law. The last
increment has the same distribution as a fresh copy taken at r, so
testing after convolution translates the operational time by r.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

theorem Test.semigroup (h : Test φ) (m : Increments P A) (ht : 0 < t) (hr : 0 ≤ r) :
    mean P A (next P A r φ) t = mean P A φ (t+r) := by
  rw [mean,mean,max_eq_left ht.le,max_eq_left (add_nonneg ht.le hr)]
  rcases hr.eq_or_lt with e|e
  · subst r
    rw [add_zero]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change (∫ v, φ (A ω t + A v 0) ∂P) = φ (A ω t)
    calc
      _ = ∫ _ : Ω, φ (A ω t) ∂P := by
        apply integral_congr_ae
        filter_upwards [m.start] with v hv
        rw [hv,add_zero]
      _ = _ := by simp
  let X := fun ω => A ω t
  let Y := fun ω => A ω r
  let Z := fun ω => A ω (t+r)-A ω t
  let G := fun p : E × E => φ (p.1+p.2)
  have hx : Measurable X := m.coordinates _
  have hy : Measurable Y := m.coordinates _
  have hz : Measurable Z := (m.coordinates _).sub (m.coordinates _)
  have hg : Measurable G := h.cont.measurable.comp (measurable_fst.add measurable_snd)
  have hs : P.map Z = P.map Y := by
    have hi := m.stationary (t+r) r e (le_add_of_nonneg_left ht.le)
    rwa [add_sub_cancel_right] at hi
  have ht' := (m.independent t ht r e).map_prod_eq_prod_map_map hx.aemeasurable hz.aemeasurable
  change P.map (fun ω => (X ω,Z ω)) = (P.map X).prod (P.map Z) at ht'
  rw [hs] at ht'
  have hi : Integrable G ((P.map X).prod (P.map Y)) :=
    (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun v => h.unit _)
  have he : (∫ ω, φ (A ω (t+r)) ∂P) = ∫ z, G z ∂(P.map X).prod (P.map Y) := by
    rw [← ht',integral_map (hx.prodMk hz).aemeasurable hg.aestronglyMeasurable]
    simp only [G,X,Z,add_sub_cancel]
  rw [he,integral_prod _ hi,integral_map hx.aemeasurable
    hi.integral_prod_left.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hh : Measurable (fun y => G (X ω,y)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  exact (integral_map hy.aemeasurable hh.aestronglyMeasurable).symm

#print axioms Test.semigroup

end NonLocalLib.Application.H3.Resolvent
