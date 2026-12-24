module

public import NonLocalLib.Application.P7
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.Softening NonLocalLib.Kernel.BondHistory
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonLocalLib.Application.P7.Fracture

/-!
# P7 · Continuous representatives of L∞ histories

A countable dense time set permits one common exceptional set for the
sampled bound and the modulus of continuity. We extend every remaining
sample path in time and set the exceptional points to zero. Two such
versions give the same trajectory almost everywhere, simultaneously
for all times.
-/

variable {X T E : Type*} [MeasurableSpace X] {m : Measure X} [MetricSpace T]
    [CompactSpace T] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]

abbrev Path (T E : Type*) [TopologicalSpace T] [NormedAddCommGroup E] (m : Measure X) :=
  C(T,Lp E ∞ m)

structure Version (w : Path T E m) where
  u : T → X → E
  cont : ∀ x, Continuous (fun t => u t x)
  meas : ∀ t, Measurable (u t)
  agrees : ∀ t, u t =ᵐ[m] ⇑(w t)
  cap : ∀ t x, ‖u t x‖ ≤ ‖w‖

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem valueBound (a : Lp E ∞ m) : ∀ᵐ x ∂m, ‖a x‖ ≤ ‖a‖ := by
  have cap : ∀ᵐ x ∂m, ‖a x‖ₑ ≤ eLpNormEssSup (⇑a) m := ae_le_eLpNormEssSup
  filter_upwards [cap] with x hx
  have h : ‖a x‖ₑ ≤ eLpNorm (⇑a) ∞ m := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]
    exact hx
  rw [Lp.norm_def]
  simpa only [toReal_eNorm] using ENNReal.toReal_mono (Lp.memLp a).eLpNorm_ne_top h

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem distanceBound (a b : Lp E ∞ m) :
    ∀ᵐ x ∂m, dist (a x) (b x) ≤ dist a b := by
  filter_upwards [valueBound (a-b),Lp.coeFn_sub a b] with x h e
  rw [e,Pi.sub_apply] at h
  simpa only [dist_eq_norm] using h

theorem existsVersion (w : Path T E m) : Nonempty (Version w) := by
  classical
  obtain ⟨s,cs,ds⟩ := TopologicalSpace.exists_countable_dense T
  let _ := cs.to_subtype
  let good := {x : X | (∀ a : s, ‖w a x‖ ≤ ‖w‖) ∧
    ∀ a b : s, dist (w a x) (w b x) ≤ dist (w a) (w b)}
  have mg : MeasurableSet good := by
    have j (a : s) := (Lp.stronglyMeasurable (w a)).measurable
    simp only [good,ofPred_and,ofPred_forall]
    exact (MeasurableSet.iInter fun a => measurableSet_le (j a).norm measurable_const).inter
      (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
        measurableSet_le ((j a).dist (j b)) measurable_const)
  have g : ∀ᵐ x ∂m, x ∈ good := by
    have u : ∀ᵐ x ∂m, ∀ a : s, ‖w a x‖ ≤ ‖w‖ := ae_all_iff.mpr fun a =>
      (valueBound (w a)).mono fun _ hx => hx.trans (w.norm_coe_le_norm _)
    exact u.and (ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
      distanceBound (w a) (w b))
  let g₀ (x : X) (a : s) := good.indicator (⇑(w a)) x
  have gc (x : X) : UniformContinuous (g₀ x) := by
    have h := (CompactSpace.uniformContinuous_of_continuous w.continuous).comp
      (uniformContinuous_subtypeVal (p := fun t => t ∈ s))
    refine Metric.uniformContinuous_iff.mpr fun ε he => ?_
    obtain ⟨δ,hδ,j⟩ := Metric.uniformContinuous_iff.mp h ε he
    refine ⟨δ,hδ,?_⟩
    intro a b hab
    by_cases e : x ∈ good
    · simp only [g₀,indicator_of_mem e]
      exact (e.2 a b).trans_lt (j hab)
    simpa only [g₀,indicator_of_notMem e,dist_self] using he
  let u (t : T) (x : X) := ds.extend (g₀ x) t
  have c (x : X) : Continuous (fun t => u t x) :=
    (ds.uniformContinuous_extend (gc x)).continuous
  have e (a : s) (x : X) : u a x = good.indicator (⇑(w a)) x :=
    ds.extend_eq (gc x).continuous a
  have ec (a : s) (x : X) (hx : x ∈ good) : u a x = w a x :=
    (e a x).trans (indicator_of_mem hx _)
  refine ⟨⟨u,c,?_,?_,?_⟩⟩
  · intro t
    obtain ⟨a,ha,lim⟩ := mem_closure_iff_seq_limit.mp (ds t)
    have h (n : ℕ) : Measurable (u (a n)) := by
      rw [show u (a n) = good.indicator (⇑(w (a n))) from funext (e ⟨a n,ha n⟩)]
      exact (Lp.stronglyMeasurable _).measurable.indicator mg
    apply measurable_of_tendsto_metrizable h
    exact tendsto_pi_nhds.mpr fun x => ((c x).tendsto t).comp lim
  · intro t
    have d : ∀ᵐ x ∂m, ∀ a : s, dist (w a x) (w t x) ≤ dist (w a) (w t) :=
      ae_all_iff.mpr fun a => distanceBound _ _
    filter_upwards [g,d] with x hx hd
    have p (b : T) : dist (u b x) (w t x) ≤ dist (w b) (w t) := by
      refine ds.denseRange_subtypeVal.induction_on b
        (isClosed_le ((c x).dist continuous_const) (w.continuous.dist continuous_const)) ?_
      intro a
      rw [ec a x hx]
      exact hd a
    exact dist_le_zero.mp (by simpa using p t)
  intro t x
  refine ds.denseRange_subtypeVal.induction_on t
    (isClosed_le (c x).norm continuous_const) ?_
  intro a
  rw [e a x]
  by_cases hx : x ∈ good
  · rw [indicator_of_mem hx]
    exact hx.1 a
  rw [indicator_of_notMem hx,norm_zero]
  exact norm_nonneg _

noncomputable def version (w : Path T E m) := (existsVersion w).some

omit [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem pairBound {w v : Path T E m} (a : Version w) (b : Version v) :
    ∀ᵐ x ∂m, ∀ t, ‖a.u t x - b.u t x‖ ≤ ‖w-v‖ := by
  obtain ⟨s,cs,ds⟩ := TopologicalSpace.exists_countable_dense T
  let _ := cs.to_subtype
  have h : ∀ᵐ x ∂m, ∀ i : s, ‖a.u i x - b.u i x‖ ≤ ‖w-v‖ := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [a.agrees i, b.agrees i,distanceBound (w i) (v i)] with x h k d
    rw [h,k]
    rw [dist_eq_norm,dist_eq_norm] at d
    exact d.trans ((w-v).norm_coe_le_norm _)
  filter_upwards [h] with x hx
  exact fun t => ds.denseRange_subtypeVal.induction_on t
    (isClosed_le ((a.cont x).sub (b.cont x)).norm continuous_const) hx

end NonLocalLib.Application.P7.Fracture

end
