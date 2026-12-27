module

public import NonLocalLib.Application.B7FlowTime
public import NonLocalLib.Application.B7Cancellation
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Local second moments bound the energy of compact smooth tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}

open B7Cancellation
open scoped ContDiff

variable {Ω : Set E} {k a q : E × E → ℝ} {φ : E → ℝ}


def moment (k : E × E → ℝ) (z : E × E) := min 1 (‖z.1-z.2‖^2) * k z

def Strip (k : E × E → ℝ) :=
  ∀ K : Set E, IsCompact K → Integrable ((Prod.fst ⁻¹' K).indicator (moment k)) ν

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem increment_bound (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x y, (φ x - φ y)^2 ≤ A * min 1 (‖x-y‖^2) := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  let A := max ((2*M)^2) ((L:ℝ)^2)
  have ha : (2*M)^2 ≤ A := le_max_left _ _
  have hb : (L:ℝ)^2 ≤ A := le_max_right _ _
  have hp := (sq_nonneg _).trans ha
  refine ⟨A,hp,fun x y => ?_⟩
  rw [← sq_abs,← Real.norm_eq_abs]
  rcases le_total 1 (‖x-y‖^2) with h|h
  · rw [min_eq_left h,mul_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (φ x) (φ y)).trans
      (by linarith only [hM x,hM y] : ‖φ x‖ + ‖φ y‖ ≤ 2*M)) 2).trans ha
  rw [min_eq_right h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hL.norm_sub_le x y) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem moment_nonneg (hk : ∀ z, 0 ≤ k z) (z : E × E) : 0 ≤ moment k z :=
  mul_nonneg (le_min zero_le_one (sq_nonneg _)) (hk z)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem incident (hk : ∀ z, 0 ≤ k z) (hs : ∀ z, k (Prod.swap z) = k z)
    {A : ℝ} (ha : 0 ≤ A) (he : ∀ x y, (φ x - φ y)^2 ≤ A * min 1 (‖x-y‖^2)) (z : E × E) :
    let F := (Prod.fst ⁻¹' tsupport φ).indicator (moment k)
    k z * (φ z.1 - φ z.2)^2 ≤ A * (F z + F z.swap) := by
  intro F
  have h₁ : ∀ p, 0 ≤ F p := fun p => indicator_nonneg (fun p _ => moment_nonneg hk p) _
  have h₂ := mul_le_mul_of_nonneg_left (he z.1 z.2) (hk z)
  rw [mul_left_comm,mul_comm (k z) (min _ _)] at h₂
  by_cases h : z.1 ∈ tsupport φ
  · refine h₂.trans (mul_le_mul_of_nonneg_left ?_ ha)
    rw [show F z = moment k z from indicator_of_mem (show z ∈ Prod.fst ⁻¹' tsupport φ from h) _]
    exact le_add_of_nonneg_right (h₁ _)
  by_cases h' : z.2 ∈ tsupport φ
  · refine h₂.trans (mul_le_mul_of_nonneg_left ?_ ha)
    have e : F z.swap = moment k z := by
      rw [show F z.swap = moment k z.swap from indicator_of_mem (show z.swap ∈ Prod.fst ⁻¹' tsupport φ from h') _,moment,hs,
        Prod.fst_swap,Prod.snd_swap,norm_sub_rev]
      rfl
    rw [e]
    exact le_add_of_nonneg_left (h₁ _)
  rw [image_eq_zero_of_notMem_tsupport h,image_eq_zero_of_notMem_tsupport h',
    sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  exact mul_nonneg ha (add_nonneg (h₁ _) (h₁ _))

end NonLocalLib.Application.B7.Flow
