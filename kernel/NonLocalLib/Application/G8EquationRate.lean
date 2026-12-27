module

public import NonLocalLib.Application.G8EquationEnergy
public import NonLocalLib.Application.G8EquationOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay of the distance to the centered ball mean
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

local notation "O" => Ω \ range p₀
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

variable [Nontrivial E]

omit [Nontrivial E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
theorem algebra {d : ℕ} {e v P I : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hB : B^2 ≤ r^d * v * (L * r^a * e)) (hI : I ≤ P * r^(a+2) * e) (M : ℝ) :
    2 * (M * B / r^d * r)^2 + 2 * I / ((r/8)^d*v) ≤
      (2*M^2*v*L + 2*P*8^d/v)*e * r^(a+2-d) := by
  rw [mul_pow,div_pow,mul_pow]
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (sq_nonneg M))
        (sq_nonneg _)) (sq_nonneg r)) (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (r/8)^d*v))).trans_eq
  rw [Real.rpow_sub_natCast hr.ne',Real.rpow_add hr,Real.rpow_two,div_pow]
  field_simp

def factor (μ : Measure E) (L M : ℝ) :=
  2*M^2*Balls.unit μ*L + 2*capacity E L*8^dim/Balls.unit μ

theorem rate (Z : Label μ Ω γ z a L R) (H : Weighted μ Ω γ f.1 f.2)
    (hr : 0 < r) (hr' : r ≤ R) (hd : dist q z = r/2)
    (he : ⇑f.1 =ᵐ[m] u)
    (hw : ∀ y ∈ ball q (r/8), |u y - u q| ≤ M * amount μ (grad μ Ω f) r z / r^dim * r) :
    (u q - mean μ z r f.1)^2 ≤
      factor μ L M * energy μ Ω γ f.2 * r^(a+2-dim) := by
  have hi := Z.subset hr'
  refine (point_cost hr hd (restrict_square H.value hi)
    (ae_restrict_of_ae_restrict_of_subset hi he) hw _).trans ?_
  exact algebra hr (unit_pos μ) (amount_square Z H hr hr') (weighted_oscillation Z H hr hr') M

end NonLocalLib.Application.G8.WeightedEq
