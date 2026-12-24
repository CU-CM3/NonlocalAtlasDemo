module

public import NonLocalLib.Application.S12InterpolationContinuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Scaling a normalized kernel to the physical horizon

Equations (2)–(4) of Leng et al. (2020). A unit-ball
profile induces the required physical moment under the
exact radial scaling, without a total-mass assumption.
We keep the effective Lamé coefficients of (8) explicit.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

open scoped NNReal

variable {δ : ℝ} {ρ : ℝ → ℝ≥0}

def physical (ι : Type*) [Fintype ι] (δ : ℝ) (ρ : ℝ → ℝ≥0) (t : ℝ) :=
  ρ (t/δ) / (Real.toNNReal δ)^(Fintype.card ι+2)

def model (ι : Type*) [Fintype ι] (δ : ℝ) (ρ : ℝ → ℝ≥0) :=
  continuum ι δ (physical ι δ ρ)

def normalized (ι : Type*) [Fintype ι] (ρ : ℝ → ℝ≥0) : Prop :=
  (∫ s in horizon ι 1, (ρ (Real.sqrt (lengthSq s)) : ℝ)*lengthSq s) = dim ι

theorem physical_measurable (ι : Type*) [Fintype ι] (δ : ℝ) (hρ : Measurable ρ) :
    Measurable (physical ι δ ρ) := by
  unfold physical
  fun_prop

theorem physical_scale (ι : Type*) [Fintype ι] (hd : 0 < δ) (ρ : ℝ → ℝ≥0) :
    scaledDensity ι δ (physical ι δ ρ) = scaledDensity ι 1 ρ := by
  funext t
  unfold scaledDensity physical
  have p : δ * t < δ ↔ t < 1 := by
    simpa using (mul_lt_mul_iff_right₀ hd : δ*t < δ*1 ↔ t < 1)
  simp only [p,one_mul,one_pow,mul_div_cancel_left₀ _ hd.ne',NNReal.coe_div,
    NNReal.coe_pow,Real.coe_toNNReal _ hd.le]
  split
  · field_simp
  simp

omit [DecidableEq ι] in
theorem physical_moment (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ) :
    (∫ s in horizon ι δ, (physical ι δ ρ (Real.sqrt (lengthSq s)) : ℝ)*lengthSq s) =
      dim ι := by
  have scale (e : ℝ) (s : ι → ℝ) : lengthSq (e • s) = e^2*lengthSq s := by
    simp [lengthSq,mul_pow,Finset.mul_sum]
  have g := physical_measurable ι δ hρ
  rw [← radial_formula g lengthSq,scaled_test hd g _ (scale δ),physical_scale ι hd,
    ← scaled_test zero_lt_one hρ lengthSq (scale 1), radial_formula hρ]
  exact eq

theorem model_bonds [Nonempty ι] (hd : 0 < δ) (hρ : Measurable ρ)
    (eq : normalized ι ρ) : SymmetricBonds (model ι δ ρ) δ :=
  radial_bonds hd (physical_measurable ι δ hρ) (physical_moment hd hρ eq)

theorem model_angular [Nonempty ι] (hd : 0 < δ) (hρ : Measurable ρ)
    (eq : normalized ι ρ) : Angular (model ι δ ρ) :=
  radial_angular hd (physical_measurable ι δ hρ) (physical_moment hd hρ eq)

def bondScale (ι : Type*) [Fintype ι] (μ : ℝ) := 2*(dim ι+2)*μ

theorem plane_strain (μ lam : ℝ) :
    bondScale (Fin 2) μ = 16*μ/2 ∧ lam-μ = 2*2*(lam-μ)/2^2 := by
  constructor <;> norm_num [bondScale,dim]
  ring

theorem elasticity (μ lam : ℝ) :
    bondScale (Fin 3) μ = 30*μ/3 ∧ lam-μ = 3*3*(lam-μ)/3^2 := by
  constructor <;> norm_num [bondScale,dim]
  ring

#print axioms model_bonds

end NonLocalLib.Application.S12.Interpolation
