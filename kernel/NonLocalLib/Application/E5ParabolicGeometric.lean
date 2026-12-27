module

public import NonLocalLib.Application.E5ParabolicConversions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From two geometric rates to a Hölder exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {a b e j s t h k d c p m w l u v A B C D L M K H α β δ κ θ ε q r R : ℝ}
variable {ξ ρ : ℝ}

theorem select_exponent (hξ : 0 < ξ) (hρ : ρ < 1) :
    ∃ α ∈ Ioo (0:ℝ) 1, ρ ≤ ξ^α := by
  have he : Tendsto (fun x : ℝ => ξ^x) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    rw [← Real.rpow_zero ξ]
    exact (continuousAt_const.rpow continuousAt_id (.inl hξ.ne')).continuousWithinAt
  have h₀ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h₁ := (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨α,ha,hb,hc⟩ := (h₀.and (h₁.and (he.eventually (lt_mem_nhds hρ)))).exists
  exact ⟨α,⟨ha,hb⟩,le_of_lt hc⟩

theorem geometric_bound (hξ : ξ ∈ Ioo (0:ℝ) 1) (hρ : 0 ≤ ρ) (ha : 0 < α)
    (he : ρ ≤ ξ^α) (hL : 0 < L) (hA : 0 < A) (hd : 0 ≤ d)
    (hz : d = 0 → u = 0) (hu : u ≤ A)
    (hs : ∀ n : ℕ, d ≤ ξ^n*L → u ≤ ρ^n*A) :
    u ≤ A/(ξ*L)^α * d^α := by
  have hξ₀ := hξ.1
  rcases hd.eq_or_lt with h|h
  · rw [hz h.symm,← h,Real.zero_rpow ha.ne',mul_zero]
  rcases le_total (d/L) 1 with hi|hi
  · obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one (div_pos h hL) hi hξ₀ hξ.2
    refine (hs n ((div_le_iff₀ hL).mp h₂)).trans ?_
    rw [pow_succ] at h₁
    have h₃ : ξ^n*(ξ*L) ≤ d := by
      rw [← mul_assoc]
      exact ((lt_div_iff₀ hL).mp h₁).le
    calc
      _ ≤ (ξ^α)^n*A := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ he n) hA.le
      _ = A/(ξ*L)^α*(ξ^n*(ξ*L))^α := by
        rw [Real.mul_rpow (by positivity : 0 ≤ ξ^n) (by positivity),← Real.rpow_natCast_mul hξ₀.le,
          ← Real.rpow_mul_natCast hξ₀.le,mul_comm (n:ℝ)]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₃ ha.le)
        (by positivity)
  have h₁ : ξ*L ≤ d := (mul_le_of_le_one_left hL.le hξ.2.le).trans
    ((one_le_div hL).mp hi)
  exact hu.trans ((div_mul_cancel₀ A (by positivity : (ξ*L)^α ≠ 0)).symm.trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₁ ha.le) (by positivity)))

end NonLocalLib.Application.E5Parabolic
