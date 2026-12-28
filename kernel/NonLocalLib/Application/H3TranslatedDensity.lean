module

public import NonLocalLib.Application.H3TestConvolution
public import NonLocalLib.Application.H3LaplaceOrbit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · The actual density under translated convolution

Pair the density in (4.7) with a bounded continuous test after a
nonnegative operational shift. Its time-Laplace transform is the
translated scalar resolvent, including the clock normalization.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

variable [SFinite μ] [μ.IsAddRightInvariant]

def acted (μ : Measure E) (p u : ℝ → E → ℝ) (φ : E → ℂ) (r t : ℝ) :=
  paired μ p φ (u t) r

def transform (μ : Measure E) (p u : ℝ → E → ℝ) (φ : E → ℂ) (s r : ℝ) :=
  laplace s (acted μ p u φ r)

theorem paired_density (m : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (h : Test φ) (hg : Stable g β κ) (hr : 0 ≤ r) (ht : 0 < t) :
    acted μ p (density g β p) φ r t = convolve g β (mean P A φ) r t := by
  have hv := h.action m r
  rw [acted,duality m d hd h (d.density_measurable hg _) (hg.density_mass ht d).2.1 hr,
    hg.test_density ht d hv.cont.measurable hv.unit,convolve]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hs := h.semigroup m (show 0 < y from hy) hr
  rw [← hd.integrate m d hv.cont.measurable hy,← hs,mean,max_eq_left (le_of_lt hy)]

theorem transformed (m : Increments P A) (d : Densities μ p) (hd : Marginals P A μ p)
    (h : Test φ) (hg : Stable g β κ) (hs : 0 < s) (hr : 0 ≤ r) :
    LaplaceIntegrable s (acted μ p (density g β p) φ r) ∧
    transform μ p (density g β p) φ s r =
      ((κ*s^(β-1):ℝ):ℂ)*orbit (mean P A φ) (κ*s^β) r := by
  have hv := transferred hg hs (h.time m) (fun _ => h.bound _) r
  have he : (fun t => (exp (-s*t):ℂ)*acted μ p (density g β p) φ r t) =ᵐ[ray]
      (fun t => (exp (-s*t):ℂ)*convolve g β (mean P A φ) r t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [paired_density m d hd h hg hr ht]
  exact ⟨hv.1.congr he.symm,(integral_congr_ae he).trans hv.2⟩

#print axioms transformed

end NonLocalLib.Application.H3.Resolvent
