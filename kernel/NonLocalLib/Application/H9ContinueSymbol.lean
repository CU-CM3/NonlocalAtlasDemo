module

public import NonLocalLib.Application.H9ContinueExpansion
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# H9 · The BDF symbols and their coefficients

The Taylor coefficients in (5) are computed by successively removing
the constant term and dividing by the coordinate. The divided slope
uses the derivative at zero. This also treats the first-order BDF
used on the primitive of the diffusion-wave load.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {F : ℂ → ℂ} {k n : ℕ} {τ α : ℝ}

def seriesTail (F : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => F
  | j+1 => dslope (seriesTail F j) 0

def coefficient (F : ℂ → ℂ) (j : ℕ) := seriesTail F j 0

theorem series_split (F : ℂ → ℂ) (j : ℕ) (z : ℂ) :
    seriesTail F j z = coefficient F j + z * seriesTail F (j+1) z := by
  have he := sub_smul_dslope (seriesTail F j) 0 z
  rw [sub_zero,smul_eq_mul] at he
  rw [coefficient,show seriesTail F (j+1) = dslope (seriesTail F j) 0 from rfl,he]
  ring

theorem series_derivative (h : DifferentiableOn ℂ F disc) (j : ℕ) :
    DifferentiableOn ℂ (seriesTail F j) disc := by
  induction j with
  | zero => exact h
  | succ j ih => exact ((ih.analyticOnNhd disc_open).dslope 0).differentiableOn

theorem series_expansion (h : DifferentiableOn ℂ F disc) (n : ℕ) :
    Expansion n F (coefficient F) := by
  refine ⟨seriesTail F (n+1),series_derivative h _,?_⟩
  intro z _
  induction n with
  | zero =>
    simpa [prefixSum,smul_eq_mul,seriesTail] using series_split F 0 z
  | succ n ih =>
    rw [ih,series_split F (n+1),prefixSum,prefixSum,sum_range_succ _ (n+1)]
    simp only [smul_eq_mul,pow_succ]
    ring

def bdf (k : ℕ) (z : ℂ) := ∑ j ∈ range k, (1-z)^(j+1) / ((j:ℂ)+1)

def symbol (k : ℕ) (τ : ℝ) (z : ℂ) := (τ:ℂ)⁻¹ * bdf k z

def fractional (k : ℕ) (τ α : ℝ) (z : ℂ) := symbol k τ z ^ (α:ℂ)

def weights (k : ℕ) (τ α : ℝ) := coefficient (fractional k τ α)

def ordinary (k : ℕ) (τ : ℝ) := coefficient (symbol k τ)

theorem symbol_diff (k : ℕ) (τ : ℝ) : Differentiable ℂ (symbol k τ) := by
  unfold symbol bdf
  fun_prop

theorem ordinary_expansion (k : ℕ) (τ : ℝ) (n : ℕ) :
    Expansion n (symbol k τ) (ordinary k τ) :=
  series_expansion (symbol_diff k τ).differentiableOn n

theorem weights_expansion (hs : ∀ z ∈ disc, symbol k τ z ∈ slitPlane) (α : ℝ) (n : ℕ) :
    Expansion n (fractional k τ α) (weights k τ α) :=
  series_expansion ((symbol_diff k τ).differentiableOn.cpow_const hs) n

#print axioms weights_expansion

end NonLocalLib.Application.H9Continue
