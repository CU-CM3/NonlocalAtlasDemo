module

public import NonLocalLib.Application.E6VariationResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The order-one solution map in Section 7

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010),
(1.1)–(1.2), Theorem 7.1 and Proposition 7.1, PDF pp. 1, 28–29.
This module treats the generator as the Fourier multiplier of (1.2).
The half-space test identity is addressed separately.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

theorem oneOrder : (1:ℝ) ∈ Ioo (0:ℝ) 2 := by norm_num

def powers (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Ioi (((finrank ℝ E:ℝ)-1)/(finrank ℝ E:ℝ))

omit [MeasurableSpace E] [BorelSpace E] in
theorem above (p : powers E) :
    max ((finrank ℝ E:ℝ)-1) 0 / (finrank ℝ E:ℝ) < p.val := by
  have hn : 1 ≤ (finrank ℝ E:ℝ) := by
    exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  rw [max_eq_left (sub_nonneg.mpr hn)]
  exact p.property

omit [MeasurableSpace E] [BorelSpace E] in
theorem positive (p : powers E) : 0 < p.val :=
  lt_of_le_of_lt (div_nonneg (le_max_right _ _) (by positivity)) (above p)

def orderOne (p : powers E) : Variation.domain E :=
  ⟨(p.val,1),positive p,oneOrder,by
    split_ifs
    · exact (show ((finrank ℝ E:ℝ)-1)/(finrank ℝ E:ℝ) < p.val from p.property).le
    exact above p⟩

def trajectory (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (z : powers E × State E) : C(ℝ≥0,State E) :=
  Variation.solution E (orderOne z.1,z.2)

theorem trajectory_continuous (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    Continuous (trajectory E) := by
  have hc : Continuous (orderOne (E := E)) := by
    unfold orderOne
    exact Continuous.subtype_mk (continuous_subtypeVal.prodMk continuous_const) _
  exact (Variation.paths E).comp ((hc.comp continuous_fst).prodMk continuous_snd)

theorem trajectory_strong (p : powers E) (f : State E) :
    FourierStrong oneOrder p.val f (trajectory E (p,f)) :=
  (Variation.canonical (orderOne p) f).2.2 (fun h => (not_le.mpr (above p) h).elim)

def segment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (t : ℝ≥0) (z : powers E × State E) : C(↥(Icc 0 t),State E) :=
  ⟨fun x => trajectory E z x.val,(trajectory E z).continuous.comp continuous_subtypeVal⟩

theorem segment_continuous (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (t : ℝ≥0) : Continuous (segment E t) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((trajectory_continuous E).comp continuous_fst).eval
    (continuous_subtypeVal.comp continuous_snd)

#print axioms segment_continuous

end NonLocalLib.Application.E5Harmonic
