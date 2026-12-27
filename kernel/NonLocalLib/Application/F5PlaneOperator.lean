module

public import NonLocalLib.Application.F5ContinueTruncation
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An intrinsic second-difference equation on the limiting hyperplane

The kernel exponent uses the ambient dimension of the original set, one
larger than the dimension of this plane. The one-sided condition is used
only at local upper contacts by affine functions plus a positive quadratic.
It does not assume pointwise existence of a principal value.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)


def exponent (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : ℝ) :=
  -(Module.finrank ℝ H : ℝ) - 1 - s

def weight (s t : ℝ) (y : H) :=
  if t ≤ ‖y‖ then ‖y‖ ^ exponent H s else (0:ℝ)

def second (f : H → ℝ) (x z : H) := f (x+z) + f (x-z) - 2*f x

def tail (s t : ℝ) (f : H → ℝ) (x : H) := ∫ z, second f x z * weight s t z

def Above (f : H → ℝ) (x v : H) (A : ℝ) :=
  ∀ᶠ z in 𝓝 (0:H), f (x+z) ≤ f x + ⟪v,z⟫ + A*‖z‖^2

def Sub (s : ℝ) (f : H → ℝ) :=
  ∀ x v A, 0 < A → Above f x v A →
    ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), -ε ≤ tail s t f x

def gauge (α : ℝ) (z : H) := 1 + ‖z‖^(1+α)

def Grows (α : ℝ) (f : H → ℝ) :=
  ∃ C > (0:ℝ), ∀ x, |f x| ≤ C * gauge α x

structure Harmonic (s α : ℝ) (f : H → ℝ) : Prop where
  con : Continuous f
  growth : Grows α f
  plus : Sub s f
  minus : Sub s (-f)

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem weight_nonneg (s t : ℝ) (y : H) : 0 ≤ weight s t y := by
  unfold weight; split <;> positivity

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem weight_le (s t : ℝ) (y : H) : weight s t y ≤ ‖y‖ ^ exponent H s := by
  unfold weight; split
  · exact le_rfl
  positivity

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem weight_mono (s : ℝ) (ht : t ≤ r) (y : H) : weight s r y ≤ weight s t y := by
  by_cases h : r ≤ ‖y‖
  · simp [weight,h,ht.trans h]
  simpa [weight,h] using weight_nonneg s t y

omit [FiniteDimensional ℝ H] in
theorem weight_meas (s t : ℝ) : Measurable (weight (H:=H) s t) := by
  unfold weight
  exact Measurable.ite (measurableSet_le measurable_const measurable_norm)
    (by fun_prop) measurable_const

theorem exponent_neg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hs : 0 < s) : exponent H s < 0 := by
  unfold exponent
  linarith [Nat.cast_nonneg (α:=ℝ) (Module.finrank ℝ H)]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem weight_smul (hr : 0 < r) (s t : ℝ) (z : H) :
    weight s (r*t) (r • z) = r^exponent H s * weight s t z := by
  simp only [weight,norm_smul,Real.norm_of_nonneg hr.le,mul_le_mul_iff_right₀ hr]
  split
  · exact Real.mul_rpow hr.le (norm_nonneg _)
  exact (mul_zero _).symm

end NonLocalLib.Application.F5.Planar
