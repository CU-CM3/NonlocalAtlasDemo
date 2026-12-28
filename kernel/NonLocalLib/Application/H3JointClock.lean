module

public import NonLocalLib.Application.H3CountSchedule
public import NonLocalLib.Application.H3FifthDirectWalk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Sampling at an independent inverse clock

Use only the two one-time attraction inputs (2.3) and (2.8),
their normalizations and the two limit processes. No density or
unproved forward path limit is required.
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

variable {V : H → ℝ → ℝ} {I : Type}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [SecondCountableTopology (E →L[ℝ] E)]
    [IsProbabilityMeasure L] [IsProbabilityMeasure Q] in
theorem motion_version (A : W → ℝ → E) (he : U =ᵐ[L] V) :
    motion A U =ᵐ[Q.prod L] motion A V := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae he] with a ha
  funext t
  simp only [motion,show U a.2 = V a.2 from ha]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [SecondCountableTopology (E →L[ℝ] E)]
    [IsProbabilityMeasure L] in
theorem clock_version (z : I → ℝ) (he : U =ᵐ[L] V) :
    clockVector U z =ᵐ[L] clockVector V z := by
  filter_upwards [he] with a ha
  funext i
  simp only [clockVector,ha]

theorem joint_clock [Fintype I] [Nonempty I] (p : Attraction P Q Y B K A) (hi : Free Q A)
    (w : Attracted R L J b U) (d : Law L U β) (hf : Free L U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1))
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) :
    TendstoInDistribution (stopped B Y q (renewals J) z) atTop (changed A U z)
      (fun _ => P.prod R) (Q.prod L) := by
  obtain ⟨V,hp,hu,he⟩ := Dependence.modification d.valid d.eval
  have hh : changed A U z =ᵐ[Q.prod L] changed A V z := by
    filter_upwards [motion_version (Q := Q) A he] with a ha
    exact funext fun i => congrFun ha (z i)
  refine TendstoInDistribution.congr (fun _ => EventuallyEq.rfl) hh.symm ?_
  have hl := (renewal_scaling w d (hf Unit) (hf I) hk z hz).2.2.congr
    (fun _ => EventuallyEq.rfl) (clock_version z he)
  have hs := p.marginals (hi I)
  have hn := renewals_measurable w.measure
  have hm' : Measurable (changed A V z) := by
    rw [← changed_exact A hp z]
    exact measurable_sample (measurable_vector (measurable_limit p.paths p.eval))
      (measurable_clockVector hp hu z)
  refine ⟨fun c => (stopped_measurable p.meas hn c).aemeasurable,hm'.aemeasurable,?_⟩
  apply tendsto_iff_seq_tendsto.mpr
  intro u hv
  have h₁ := (scale_infinite hk).comp hv
  have ht := observe (Direct.vectors p.meas p.indep p.same hs p.paths p.eval h₁)
    (fun _ => measurable_vector (measurable_scaled p.meas _ _))
    (measurable_vector (measurable_limit p.paths p.eval))
    (fun _ => scaledCount_measurable hn _) (measurable_clockVector hp hu z)
    (fun x => subsequence (hs x) h₁) (subsequence hl hv)
  rw [changed_exact A hp z] at ht
  apply ht.tendsto.congr'
  filter_upwards [h₁.eventually (eventually_gt_atTop 0)] with n hpos
  simp only [Function.comp_apply, Measure.toProbabilityMeasure_inj]
  exact congrArg (fun f => Measure.map f (P.prod R))
    (stopped_exact B Y q (renewals J) z (c := u n) hpos)

#print axioms joint_clock

end NonLocalLib.Application.H3.Jump
