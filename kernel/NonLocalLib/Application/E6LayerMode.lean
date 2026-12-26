module

public import NonLocalLib.Application.E6ColumnContinuous
public import NonLocalLib.Application.E5HarmonicVanish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The weighted extension norm of compact separated tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Layer

open E5Harmonic Column Spectral Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {p q : Height} {ξ : E}

abbrev Space (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  Lp Fiber 2 (volume : Measure E)

def probe (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (f : tests E) (ξ : E) :=
  spectrum f ξ • voice hσ p (E5Harmonic.rate ξ)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [InnerProductSpace ℝ E] in
theorem positive (hξ : ξ ≠ 0) : 0 < E5Harmonic.rate ξ :=
  mul_pos (by positivity) (norm_pos_iff.mpr hξ)

omit [Nontrivial E] in
theorem continuous_probe (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (f : tests E)
    (hξ : ξ ≠ 0) : ContinuousAt (probe hσ p f) ξ := by
  have h : Continuous (E5Harmonic.rate : E → ℝ) := continuous_const.mul continuous_norm
  exact (spectrum_ct f).continuousAt.smul ((voice_cont hσ p (positive hξ)).comp h.continuousAt)

theorem probe_mem (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (f : tests E) :
    MemLp (probe hσ p f) 2 volume := by
  have hc : ContinuousOn (probe hσ p f) ({0}ᶜ : Set E) :=
    fun ξ h => (continuous_probe hσ p f h).continuousWithinAt
  have ha : AEStronglyMeasurable (probe hσ p f) volume := by
    have he := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
    rwa [Measure.restrict_eq_self_of_ae_mem (Measure.ae_ne volume (0:E))] at he
  rw [memLp_two_iff_integrable_sq_norm ha]
  have h := ((spectral_rate f).mul_const (moment σ p.val p.val)).add
    ((spectral_int f).mul_const (moment σ (deriv p.val) (deriv p.val)))
  apply h.congr
  filter_upwards [Measure.ae_ne volume (0:E)] with ξ hξ
  rw [probe,norm_smul,mul_pow,Column.square hσ p (positive hξ)]
  simp only [Pi.add_apply]
  ring

def mode (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (f : tests E) : Space E :=
  (probe_mem hσ p f).toLp _

theorem rep (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (f : tests E) :
    ⇑(mode hσ p f) =ᵐ[volume] probe hσ p f := (probe_mem hσ p f).coeFn_toLp

#print axioms probe_mem

end Layer

end NonLocalLib.Application.E6Continue
