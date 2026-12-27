module

public import NonLocalLib.Application.C9DirichletMixture
public import NonLocalLib.Application.C10Average
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bessel potential as a contractive average for every finite p
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}

open C10.Average
variable {p : ℝ≥0∞}


def lawG (n : ℕ) (s : ℝ) :=
  (volume : Measure (Space n)).withDensity (fun x => ENNReal.ofReal (g s x))

theorem probG (n : ℕ) (hs : 0 < s) : IsProbabilityMeasure (lawG n s) := by
  constructor
  rw [lawG,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (g_int n hs) (ae_of_all _ (g_pos hs)),
    g_one n hs, ENNReal.ofReal_one]

def convolve (s : ℝ) (u : X → ℝ) (x : X) := ∫ z, g s z * u (x-z)

theorem meanG (hs : 0 < s) (u : X → ℝ) :
    mean (movePoint n) (lawG n s) u = convolve s u := by
  funext x
  unfold mean lawG convolve
  rw [integral_withDensity_eq_integral_toReal_smul
    (g_meas n s).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (g_pos hs z)]
  rfl

theorem mean_est (ν : Measure X) [IsProbabilityMeasure ν]
    (hp : 1 ≤ p) (ht : p ≠ ⊤) (hu : MemLp u p volume) :
    MemLp (mean (movePoint n) ν u) p volume ∧
      eLpNorm (mean (movePoint n) ν u) p volume ≤ eLpNorm u p volume := by
  obtain ⟨h,i⟩ := momentBound ν hp ht (moved (movePoint n) ν hu)
  have h₀ := (zero_lt_one.trans_le hp).ne'
  have he (z : X) : (∫ x, ‖u ((movePoint n).move z x)‖ ^ p.toReal) =
      ∫ x, ‖u x‖ ^ p.toReal := integral_sub_right_eq_self (μ:=volume) (fun x => ‖u x‖ ^ p.toReal) z
  simp only [he,integral_const,probReal_univ,one_smul] at i
  refine ⟨h,?_⟩
  change MemLp (mean (movePoint n) ν u) p volume at h
  rw [h.eLpNorm_eq_integral_rpow_norm h₀ ht,hu.eLpNorm_eq_integral_rpow_norm h₀ ht]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) i (by positivity))

theorem convolve_est (hs : 0 < s) (hp : 1 ≤ p) (ht : p ≠ ⊤) (hu : MemLp u p volume) :
    MemLp (convolve s u) p volume ∧ eLpNorm (convolve s u) p volume ≤ eLpNorm u p volume := by
  have := probG n hs
  rw [← meanG hs]
  exact mean_est _ hp ht hu

end NonLocalLib.Application.C9.Dirichlet
