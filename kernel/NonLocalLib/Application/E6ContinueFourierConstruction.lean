module

public import NonLocalLib.Application.E6ContinueFourierWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Transport of the constructed trajectory

Every compact spacetime test is handled, including tests that are
only C¹. The pressure gradient supplied by the construction exists
at every positive time. Only almost-everywhere energy is recorded
in the resulting Fourier weak solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

theorem from_construction (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (h : Weak volume (bond E σ) m f U) :
    FourierWeak hσ m f U := by
  obtain ⟨G,hG,hi⟩ := h.pressure_energy
  have hmem (t : ℝ) (ht : 0 < t) : G t ∈ JumpSpace E σ := pressure_mem hσ hm (hG t ht)
  refine ⟨h.initial,h.time,fun t => direct E hσ (G t),?_,?_⟩
  · exact Eventually.of_forall fun t ht =>
      direct_representative hσ (hmem t ht) (hG t ht)
  intro a b ha hb
  obtain ⟨hg,ht⟩ := hi a b ha hb
  refine ⟨hg.continuousLinearMap_comp _,?_⟩
  intro φ hd hk hz
  obtain ⟨W,hW,hl,hr,he⟩ := ht φ hd hk
  have hw (t : ℝ) : W t ∈ JumpSpace E σ := test_mem hσ hd hk t (hW t).toLift
  have heq : (fun t => ⟪G t,W t⟫) =ᵐ[volume.restrict (Ioc a b)]
      fun t => ⟪direct E hσ (G t),direct E hσ (W t)⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact (inner_direct hσ (hmem t (ha.trans ht'.1)) (hw t)).symm
  refine ⟨fun t => direct E hσ (W t),
    fun t => direct_representative hσ (hw t) (hW t).toLift,hl,hr.congr heq,?_⟩
  have zero (t : ℝ) (ht : t ∉ Ioo a b) : lin volume (slice φ t) (U t.toNNReal) = 0 := by
    unfold lin
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun x => by simp only [slice,hz t ht,mul_zero,Pi.zero_apply]
  rw [zero b (by simp),zero a (by simp),sub_zero] at he
  exact (sub_eq_zero.mp he).trans (integral_congr_ae heq)

#print axioms from_construction

end Spectral

end NonLocalLib.Application.E6Continue
