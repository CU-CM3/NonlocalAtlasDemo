module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint convergence for independent limits

A product operation on probability measures yields a limit theorem for independent pairs. The same construction handles coordinates of finite time vectors.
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
    {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem pair {X : ι → Ω → E} {Y : ι → Ω → F} {A : W → E} {B : W → F}
    (hX : TendstoInDistribution X l A (fun _ => P) Q)
    (hY : TendstoInDistribution Y l B (fun _ => P) Q)
    (hi : ∀ i, IndepFun (X i) (Y i) P) (he : IndepFun A B Q) :
    TendstoInDistribution (fun i ω => (X i ω,Y i ω)) l (fun w => (A w,B w)) (fun _ => P) Q := by
  obtain ⟨hx,ha,tx⟩ := hX
  obtain ⟨hy,hb,ty⟩ := hY
  refine ⟨fun i => (hx i).prodMk (hy i),ha.prodMk hb,?_⟩
  have h := (ProbabilityMeasure.continuous_prod (α := E) (β := F)).continuousAt.tendsto.comp
    (tx.prodMk_nhds ty)
  convert h using 1
  · funext i
    apply Subtype.ext
    exact (hi i).map_prod_eq_prod_map_map (hx i) (hy i)
  congr 1
  apply Subtype.ext
  exact he.map_prod_eq_prod_map_map ha hb

omit [SecondCountableTopology E] in
theorem same {X Y : ι → Ω → E} {A B : W → E}
    (h : TendstoInDistribution X l A (fun _ => P) Q)
    (hi : ∀ i, IdentDistrib (X i) (Y i) P P) (ha : IdentDistrib A B Q Q) :
    TendstoInDistribution Y l B (fun _ => P) Q := by
  refine ⟨fun i => (hi i).aemeasurable_snd,ha.aemeasurable_snd,?_⟩
  convert h.tendsto using 1
  · funext i
    exact Subtype.ext (hi i).map_eq.symm
  congr 1
  exact Subtype.ext ha.map_eq.symm

#print axioms pair
#print axioms same

end NonLocalLib.Kernel.IndependentLimits
