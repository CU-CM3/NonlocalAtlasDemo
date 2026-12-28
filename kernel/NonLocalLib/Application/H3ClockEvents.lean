module

public import NonLocalLib.Application.H3RenewalPath
public import NonLocalLib.Kernel.GraphLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H3 · Path events and the composed spatial normalization

The count is measurable at each time, and the inverse clock has a
version on which all sample paths are continuous. The composed matrix
normalization has the claimed regular variation. The spatial exponent
is evaluated at the beta power of the scale factor.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod
open IndependentLimits Clock Payoff
open InverseClock Renewal

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

variable {K : ℝ → E →L[ℝ] E} [SecondCountableTopology (E →L[ℝ] E)]

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b : ℕ → ℝ} {q : ℝ → ℝ} {c β : ℝ}

omit [SecondCountableTopology (E →L[ℝ] E)] in
theorem trials_measurable (hm : ∀ i, Measurable (Y i)) (hw : ∀ i, Measurable (J i))
    (hc : 0 < c) {C : Set (ℝ → E)} (hC : ClosedM C) :
    MeasurableSet (trials B Y q J c ⁻¹' C) := by
  refine measurable_graph (trials_regular Y B q J hc) ?_ hC
  intro t
  have h₁ : Measurable (fun a : Ω × ℕ => walk Y a.2 a.1) := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun ω => ∑ j ∈ Finset.range n, Y j ω)
    fun_prop
  exact (B (q c)).continuous.measurable.comp
    (h₁.comp (measurable_fst.prodMk ((index_measurable hw c t).comp measurable_snd)))

omit [SecondCountableTopology (E →L[ℝ] E)] [IsProbabilityMeasure Q] in
theorem motion_measurable (ha : ∀ w, IsCadlag (A w)) (he : ∀ t, Measurable (fun w => A w t))
    (d : Law L U β) {C : Set (ℝ → E)} (hC : ClosedM C) :
    NullMeasurableSet (motion A U ⁻¹' C) (Q.prod L) := by
  obtain ⟨V,hp,hu,hv⟩ := Dependence.modification d.valid d.eval
  have hm : MeasurableSet (motion A V ⁻¹' C) := by
    refine measurable_graph ?_ ?_ hC
    · intro p
      exact composed (x := A p.1) (N := inverse (V p.2)) (ha p.1)
        (hp p.2).inverse_monotone (hp p.2).inverse_continuous
    intro t
    exact (Change.joint ha he).comp
      (measurable_fst.prodMk ((RandomTime.inverse_measurable hp hu t).comp measurable_snd))
  apply hm.nullMeasurableSet.congr
  filter_upwards [motion_version (Q := Q) A hv] with w hw
  simp only [mem_preimage,hw]

omit [SecondCountableTopology E] in
theorem composed_scale (p : Attraction P Q Y B K A) (w : Attracted R L J b U)
    (d : Law L U β) (hf : Free L U) (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1))
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r => Matrix.quotient B (q (r*y)) (q r)) atTop (𝓝 (K (y^β))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have h : Tendsto (fun r : ℝ => r*y) atTop atTop := tendsto_id.atTop_mul_const hy
  have hq := scale_infinite hk
  exact p.regular.transfer ((hq.comp h).comp hu) (hq.comp hu) (Real.rpow_pos_of_pos hy β)
    ((Clock.regular w d (hf Unit) hk _ hy).comp hu)

#print axioms trials_measurable
#print axioms motion_measurable
#print axioms composed_scale

end NonLocalLib.Application.H3.Jump
