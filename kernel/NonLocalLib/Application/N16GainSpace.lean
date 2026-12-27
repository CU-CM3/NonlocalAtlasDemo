module

public import NonLocalLib.Application.N16GainScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Weighted Fourier spaces and dual orders

The weight max(1,‖ξ‖) gives the inhomogeneous Sobolev scale, including
negative exponents for restrictions of loads.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

def mass (a : ℝ) (U : X → ℂ) (x : X) := (W a x * ‖U x‖)^2

structure Reg (a : ℝ) (U : X → ℂ) : Prop where
  meas : Measurable U
  finite : Integrable (mass a U)

theorem mass_nn (a : ℝ) (U : X → ℂ) (x : X) : 0 ≤ mass a U x := sq_nonneg _

theorem mass_meas (a : ℝ) (h : Measurable U) : Measurable (mass a U) :=
  ((W_meas _).mul h.norm).pow_const 2

theorem mass_mono (ha : a ≤ b) (U : X → ℂ) (x : X) : mass a U x ≤ mass b U x :=
  pow_le_pow_left₀ (mul_nonneg (W_pos _ _).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (W_mono ha x) (norm_nonneg _)) 2

theorem Reg.lower (h : Reg b U) (ha : a ≤ b) : Reg a U := by
  refine ⟨h.meas,h.finite.mono' (mass_meas _ h.meas).aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (mass_nn _ _ _)]
  exact mass_mono ha _ _

theorem mass_zero (U : X → ℂ) (x : X) : mass 0 U x = ‖U x‖^2 := by
  simp [mass,W]

theorem Reg.plain (h : Reg a U) (ha : 0 ≤ a) : Integrable (fun x => ‖U x‖^2) := by
  simpa only [show mass 0 U = (fun x => ‖U x‖^2) from funext (mass_zero U)] using (h.lower ha).finite

theorem mass_add (a : ℝ) (U V : X → ℂ) (x : X) :
    mass a (U+V) x ≤ 2*(mass a U x + mass a V x) := by
  simp only [mass,mul_pow,Pi.add_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U x) (V x)) 2
  have he : ‖U x + V x‖^2 ≤ 2*(‖U x‖^2 + ‖V x‖^2) := by
    nlinarith only [h,sq_nonneg (‖U x‖ - ‖V x‖)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (W a x))]

theorem Reg.add (hu : Reg a U) (hv : Reg a V) : Reg a (U+V) := by
  have hm := hu.meas.add hv.meas
  refine ⟨hm,((hu.finite.add hv.finite).const_mul (2:ℝ)).mono'
    (mass_meas _ hm).aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (mass_nn _ _ _)]
  exact mass_add _ _ _ _

theorem Reg.congr (hu : Reg a U) (hv : Measurable V) (h : ∀ᵐ x, ‖V x‖ = ‖U x‖) :
    Reg a V := by
  refine ⟨hv,hu.finite.congr ?_⟩
  filter_upwards [h] with x hx
  simp only [mass,hx]

end NonLocalLib.Application.N16.Gain
