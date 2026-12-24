module

public import NonLocalLib.Kernel.Profile
public import NonLocalLib.Kernel.Spectral
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Positivity

/-!
# Du–Yang (2016), §2, pp. 1904–1905

Use the exact Fourier representation (2.9). The negative operator has positive
eigenvalues. The normalized Haar L² norm on a circle of length 2π differs from
the unnormalized norm by the same factor on both sides. No pseudospectral,
aliased or nonlinear discretization is included.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S02
open NonLocalLib.Kernel NonLocalLib.Kernel.Symbol AddCircle Set Real MeasureTheory

local instance period_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Normalized L² on the periodic interval. -/
abbrev Periodic := Lp ℂ 2 (haarAddCircle (T := 2 * π))

/-- The mean mode is omitted from the common data and both solutions. -/
def wave (n : ℤ) : Periodic := AddCircle.fourierLp (T := 2 * π) 2 n

theorem orthogonal : Orthonormal ℂ wave := AddCircle.orthonormal_fourier (T := 2 * π)

def load (s : Finset ℤ) (f : ℤ → ℂ) : Periodic := ∑ n ∈ s, f n • wave n

def nonlocalSolution (ρ : ℝ → ℝ) (δ : ℝ) (s : Finset ℤ) (f : ℤ → ℂ) : Periodic :=
  Spectral.apply s wave f fun n => 1 / eigen ρ δ n

def localSolution (s : Finset ℤ) (f : ℤ → ℂ) : Periodic :=
  Spectral.apply s wave f fun n => 1 / (n : ℝ) ^ 2

-- claim: S02-lemma-1@1
/-- Fourier formulation of (2.10) for arbitrary finite nonzero modes on the
2π-circle. The constant 1/2 is independent of the profile, cutoff and horizon.
We take (2.9) as the solution formula. Identification with the singular spatial
integral and the paper's normalization is a separate step. -/
theorem uniformSpectralError {ρ : ℝ → ℝ} (H : Normalized ρ)
    (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1)) {δ : ℝ} (hδ : 0 < δ)
    (s : Finset ℤ) (h0 : (0 : ℤ) ∉ s) (f : ℤ → ℂ) :
    ‖nonlocalSolution ρ δ s f - localSolution s f‖ ≤ δ ^ 2 / 2 * ‖load s f‖ := by
  apply Spectral.difference orthogonal s f _ _ (by positivity)
  intro n hn
  exact H.inverse_gap hρ hδ (Int.cast_ne_zero.mpr (by rintro rfl; contradiction))
#print axioms uniformSpectralError

-- claim: S02-corollary-2@1
/-- The smoothed difference L₀⁻²(Lδ − L₀) has multiplier bounded by δ²/12.
This is an L² bound for exact finite Fourier synthesis. It uses only the second
moment, with no decreasing-profile assumption. The link to the original
integral operators is through their Fourier symbols. -/
theorem smoothedDifference {ρ : ℝ → ℝ} (H : Normalized ρ)
    {δ : ℝ} (hδ : 0 < δ) (s : Finset ℤ) (h0 : (0 : ℤ) ∉ s) (f : ℤ → ℂ) :
    ‖Spectral.apply s wave f (fun n => ((n : ℝ) ^ 2 - eigen ρ δ n) / (n : ℝ) ^ 4)‖ ≤
      δ ^ 2 / 12 * ‖load s f‖ := by
  apply Spectral.multiplier orthogonal s f _ (by positivity)
  intro n hn
  exact H.smoothed_gap hδ (Int.cast_ne_zero.mpr (by rintro rfl; contradiction))
#print axioms smoothedDifference

end NonLocalLib.Application.S02
