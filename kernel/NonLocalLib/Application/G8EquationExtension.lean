module

public import NonLocalLib.Application.G8EquationClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero extension from the variational space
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

def value (μ : Measure E) (Ω : Set E)
    (f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)) : E → ℝ := Ω.indicator ⇑f.1
def grad (μ : Measure E) (Ω : Set E)
    (f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)) : E → E →L[ℝ] ℝ := Ω.indicator ⇑f.2

theorem extended (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (f : 𝓥 × 𝓓) :
    Integrable (value μ Ω f) μ ∧ Integrable (grad μ Ω f) μ := by
  let : IsFiniteMeasure m := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  exact ⟨(integrable_indicator_iff ho.measurableSet).mpr ((Lp.memLp f.1).integrable (by norm_num)),
    (integrable_indicator_iff ho.measurableSet).mpr ((Lp.memLp f.2).integrable (by norm_num))⟩

theorem extended_parts (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : Test U ψ) (hi : U ⊆ Ω) (v : E) (hf : f ∈ hPairs m) :
    (∫ y, ψ y * grad μ Ω f y v ∂μ) = -∫ y, value μ Ω f y * directional ψ v y ∂μ := by
  have he : (fun y => ψ y * grad μ Ω f y v) = (fun y => ψ y * f.2 y v) := by
    ext y
    by_cases hy : y ∈ Ω
    · rw [grad,indicator_of_mem hy]
    rw [zero_outside h (mt (@hi y) hy),zero_mul,zero_mul]
  have he' : (fun y => value μ Ω f y * directional ψ v y) =
      (fun y => f.1 y * directional ψ v y) := by
    ext y
    by_cases hy : y ∈ Ω
    · rw [value,indicator_of_mem hy]
    rw [zero_outside (h.diff v) (mt (@hi y) hy),mul_zero,mul_zero]
  rw [he,he']
  have ht := closed_parts ho hb h hi v hf
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [zero_outside h (mt (@hi y) hy),zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [zero_outside (h.diff v) (mt (@hi y) hy),mul_zero])] at ht
  exact ht

end NonLocalLib.Application.G8.WeightedEq
