module

public import NonLocalLib.Kernel.IndependentLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reindex and multiply by a deterministic limit

The scaling may vary with a real or integer index. Sampling the sequence need not be monotone.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.IndependentLimits

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} {Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ι : Type*} {l : Filter ι}
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
theorem follow {κ : Type*} {u : Filter κ} {f : κ → ι}
    {X : ι → Ω → E} {Y : W → E}
    (h : TendstoInDistribution X l Y (fun _ => P) Q) (hf : Tendsto f u l) :
    TendstoInDistribution (fun n => X (f n)) u Y (fun _ => P) Q :=
  ⟨fun _ => h.forall_aemeasurable _,h.aemeasurable_limit,h.tendsto.comp hf⟩

omit [SecondCountableTopology E] in
theorem deterministic {f : ι → E} {z : E} (hf : Tendsto f l (𝓝 z)) :
    TendstoInDistribution (fun i (_ : Ω) => f i) l (fun _ : W => z) (fun _ => P) Q := by
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun i => aemeasurable_const) aemeasurable_const).mpr
  intro g
  simpa [Function.comp_def] using (g.continuous.continuousAt (x := z)).tendsto.comp hf

theorem rescale {X : ι → Ω → ℝ} {Y : W → ℝ} {f : ι → ℝ} {z : ℝ}
    (h : TendstoInDistribution X l Y (fun _ => P) Q) (hf : Tendsto f l (𝓝 z)) :
    TendstoInDistribution (fun i ω => f i*X i ω) l (fun w => z*Y w) (fun _ => P) Q := by
  have hp := pair (deterministic hf) h (fun _ => indepFun_const_left _ _) (indepFun_const_left _ _)
  exact hp.continuous_comp (g := fun p : ℝ × ℝ => p.1*p.2) (by fun_prop)

#print axioms rescale
#print axioms follow

end NonLocalLib.Kernel.IndependentLimits
