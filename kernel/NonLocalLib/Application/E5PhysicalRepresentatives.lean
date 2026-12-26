module

public import NonLocalLib.Application.E5PhysicalTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Boundary representatives in physical space

The trace is defined by taking the limits of boundary restrictions
of the same compact tensors that approximate the physical gradient.
Constants are immaterial for the homogeneous Dirichlet seminorm.
The equivalence below identifies this definition with the completed
Fourier trace, without assuming an extension formula.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Physical
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


variable {W : Dir E} {w : E → ℝ}

def HasTrace (W : Dir E) (w : E → ℝ) :=
  Measurable w ∧ ∃ (a : ℕ → SumTest E) (c : ℕ → ℝ),
    Tendsto (fun n => intoClosure (realSum E) (a n)) atTop (𝓝 W) ∧
    ∀ᵐ x : E, Tendsto (fun n => (traceSum E (a n)).val x + c n) atTop (𝓝 (w x))

theorem trace_tendsto {a : ℕ → SumTest E}
    (ha : Tendsto (fun n => intoClosure (realSum E) (a n)) atTop (𝓝 W)) :
    Tendsto (fun n => intoClosure (fourierMap E oneOrder) (traceSum E (a n))) atTop
      (𝓝 (trace E W)) :=
  (((trace E).continuous.tendsto W).comp ha).congr'
    (Eventually.of_forall fun n => trace_sum (a n))

theorem HasTrace.represents (h : HasTrace W w) : Represents w (trace E W) := by
  obtain ⟨hm,a,c,ha,hc⟩ := h
  exact ⟨hm,fun n => traceSum E (a n),c,trace_tendsto ha,hc⟩

theorem hasTrace_of_represents (hr : Represents w (trace E W)) : HasTrace W w := by
  have h := hr.lift
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_seq_limit.mp (dense_image (realSum E) W)
  choose a ha using hq
  have ha' : Tendsto (fun n => intoClosure (realSum E) (a n)) atTop (𝓝 W) :=
    hq'.congr' (Eventually.of_forall fun n => (ha n).symm)
  let f := fun n => traceSum E (a n)
  have hl := trace_tendsto ha'
  have he : Tendsto (fun n => difference oneOrder (f n)) atTop
      (𝓝 (inverse E oneOrder (trace E W))) := by
    simpa only [Function.comp_def,inverse_test] using
      ((inverse E oneOrder).continuous.tendsto (trace E W)).comp hl
  obtain ⟨s,hs,ht⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
  have hp : ∀ᵐ z ∂bond E 1,
      Tendsto (fun n => inc (f (s n)).val z) atTop (𝓝 (inc w z)) := by
    filter_upwards [ht,h.rep,ae_all_iff.mpr fun n => (difference_lift oneOrder (f n)).rep]
      with z hz h' hr
    rw [← h']
    exact hz.congr' (Eventually.of_forall fun n => hr _)
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod (product_limit oneOrder hp)).exists
  refine ⟨h.meas,fun n => a (s n),fun n => w y - (f (s n)).val y,ha'.comp hs.tendsto_atTop,?_⟩
  filter_upwards [hy] with x hx
  have hv := tendsto_const_nhds (x := w y) |>.sub hx
  simp only [inc,sub_sub_cancel] at hv
  apply hv.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [f]
  ring


theorem hasTrace_iff : HasTrace W w ↔ Represents w (trace E W) :=
  ⟨HasTrace.represents,hasTrace_of_represents⟩

#print axioms hasTrace_iff

end NonLocalLib.Application.E5Physical
