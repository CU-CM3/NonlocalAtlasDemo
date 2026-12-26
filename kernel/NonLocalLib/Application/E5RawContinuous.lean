module

public import NonLocalLib.Application.E5RawIntegrated
public import NonLocalLib.Application.E5RawReference
public import NonLocalLib.Application.E5RawUniqueness
public import NonLocalLib.Application.E5VelocityResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Identifying the continuous representative without assuming it

A weak energy trace in Definition 2.2 need only be integrable in
time and attain its initial condition in L¹. The argument identifies
its continuous representative by comparing integrated gradients,
without invoking Theorem 2.1 as a hypothesis.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Raw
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


open E5Physical E5Velocity E6Continue.Distribution E6Continue.Density
variable {P Q : ℝ → Energy (bond E 1)} {W : ℝ → Dir E} {t : ℝ}

def Agrees (U V : ℝ≥0 → State E) :=
  ∀ᵐ t : ℝ, 0 < t → U t.toNNReal = V t.toNNReal

theorem representative (hm : 0 < m) (hf : MemLp (⇑f) ⊤ volume)
    (h : EnergyTrace m f U) :
    ∃! V, E5Physical.Weak m f V ∧ Agrees U V := by
  obtain ⟨V,hV⟩ := E6Continue.Spectral.exists_strong oneOrder hm f
    (fun _ => ⟨⊤,ENNReal.ofReal_lt_top,hf⟩)
  have hv := from_fourier hV.toFourierWeak
  obtain ⟨Q,hQ⟩ := reference hm hf hv
  obtain ⟨P,hP⟩ := h.integrated
  refine ⟨V,⟨weak_of_boundary hv,hP.unique hQ hm⟩,?_⟩
  intro R hR
  obtain ⟨_,_,hT⟩ := E6EulerFlow.fractional (volume : Measure E) oneOrder
    (coefficient_pos (E := E) oneOrder) hm
  exact funext (fun t => (hR.1.boundary.identify hm hT t).trans (hv.identify hm hT t).symm)

theorem initial_segment {F : ℝ → ℝ} (ha : 0 < a) (_hb : a ≤ b)
    (hz : ∀ t, t < a → F t = 0) :
    (∫ t in Ioc 0 b, F t) = ∫ t in Ioc a b, F t := by
  have hs : (Ioc 0 b).indicator F =ᵐ[volume] (Ioc a b).indicator F := by
    filter_upwards [Measure.ae_ne volume a] with t ht
    rcases lt_or_gt_of_ne ht with h|h
    · simp only [indicator_apply,hz t h,ite_self]
    have h' : t ∈ Ioc 0 b ↔ t ∈ Ioc a b := by
      simp only [mem_Ioc,h,ha.trans h,true_and]
    simp only [indicator_apply,h']
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  exact integral_congr_ae hs

omit [Nontrivial E] in
theorem transfer (h : Agrees U V) (hw : RawEquations m U W) :
    Equations m V W := by
  constructor
  · filter_upwards [h,hw.1] with t ht ht' hp
    rw [← ht hp]
    exact ht' hp
  intro a b ha hb
  obtain ⟨hm,he⟩ := hw.2 b (ha.trans_le hb)
  refine ⟨hm.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left ha.le) le_rfl),?_⟩
  intro η hη p u
  have hη₀ : TimeTest 0 b η := ⟨hη.1,fun t ht =>
    hη.2 t (fun h => ht ⟨ha.trans h.1,h.2⟩)⟩
  have hz (t : ℝ) (ht : t < a) : deriv η t = 0 := by
    have hc : η =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact hη.2 _ (fun h => (not_lt_of_ge hs.le) h.1)
    exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hc).deriv
  have e := he η hη₀ p u
  rw [initial_segment ha hb (fun t ht => by rw [hz t ht,mul_zero]),
    initial_segment ha hb (fun t ht => by
      rw [hη.2 t (fun h => (not_lt_of_ge ht.le) h.1),mul_zero])] at e
  rw [← e]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  rw [ht (ha.trans ht'.1)]

#print axioms representative
#print axioms transfer

end NonLocalLib.Application.E5Raw
