module

public import NonLocalLib.Application.F4InteriorDebt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, one exponent for the whole range of orders

The recurrence keeps the new tail cost inside a fixed fraction of
the oscillation. The ratio approaches one with the Hölder exponent.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {θ q H : ℝ}

def ρ : ℝ := 1/16
theorem rho_pos : 0 < ρ := by norm_num [ρ]
theorem rho_lt : ρ < 1 := by norm_num [ρ]

structure Rate (n : ℕ) (b s θ q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  drop : 1-q ≤ θ/8
  tail : θ/8*ρ^s + 8*b*P n s*(1-q) ≤ θ/8*q

theorem rate_exists (n : ℕ) (b : ℝ) (hs : 0 < s) (hθ : 0 < θ) :
    ∃ α ∈ Ioo (0:ℝ) 1, Rate n b s θ (ρ^α) := by
  have hq : Tendsto (fun α : ℝ => ρ^α) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((Real.continuous_const_rpow rho_pos.ne').tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h₁ : ∀ᶠ α : ℝ in 𝓝[>] 0, α ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have h₂ : ∀ᶠ α : ℝ in 𝓝[>] 0, 1-ρ^α < θ/8 := by
    have hh : Tendsto (fun α : ℝ => 1-ρ^α) (𝓝[>] 0) (𝓝 (1-1:ℝ)) :=
      tendsto_const_nhds.sub hq
    exact hh.eventually (gt_mem_nhds (by linarith))
  have h₃ : ∀ᶠ α : ℝ in 𝓝[>] 0,
      θ/8*ρ^s + 8*b*P n s*(1-ρ^α) < θ/8*ρ^α := by
    have hl : Tendsto (fun α : ℝ => θ/8*ρ^s + 8*b*P n s*(1-ρ^α))
        (𝓝[>] 0) (𝓝 (θ/8*ρ^s + 8*b*P n s*(1-1))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hq))
    have hr : Tendsto (fun α : ℝ => θ/8*ρ^α) (𝓝[>] 0) (𝓝 (θ/8*1)) :=
      tendsto_const_nhds.mul hq
    have hh : θ/8*ρ^s + 8*b*P n s*(1-1) - θ/8*1 < 0 := by
      have h := Real.rpow_lt_one rho_pos.le rho_lt hs
      nlinarith
    filter_upwards [(hl.sub hr).eventually (gt_mem_nhds hh)] with α hα
    exact sub_neg.mp hα
  obtain ⟨α,hα,h₂',h₃'⟩ := (h₁.and (h₂.and h₃)).exists
  exact ⟨α,hα,Real.rpow_pos_of_pos rho_pos _,Real.rpow_lt_one rho_pos.le rho_lt hα.1,
    h₂'.le,h₃'.le⟩

theorem Rate.cost [NeZero n] (h : Rate n b s θ q)
    (hs : 0 < s) (hσ : σ ∈ Ico s 2) (hb : 0 < b) (hθ : 0 < θ)
    (hr : 0 < r) (hH : 0 < H)
    (hc : (C+2*b*T)*r^σ ≤ θ/8*H) :
    (C+2*b*(T+((1-q)*H)*P n s*(r/32)^(-σ)))*(r/16)^σ ≤ θ/8*(q*H) := by
  have hρ := rho_pos
  have hr' : 0 < r/32 := by positivity
  have he : (r/32)^(-σ) * (r/16)^σ = (2:ℝ)^σ := by
    rw [show r/16 = (r/32)*2 by ring,Real.mul_rpow hr'.le (by norm_num),← mul_assoc,
      ← Real.rpow_add hr',neg_add_cancel,Real.rpow_zero,one_mul]
  have hrate : (C+2*b*T)*(r/16)^σ ≤ θ/8*H*ρ^s := by
    rw [show r/16 = r*ρ by unfold ρ; ring,Real.mul_rpow hr.le hρ.le,← mul_assoc]
    exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_ge hρ rho_lt.le hσ.1)
      (by positivity) (by positivity)
  have h₂ : (r/32)^(-σ) * (r/16)^σ ≤ 4 := he.trans_le
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hσ.2.le).trans_eq
      (by norm_num [Real.rpow_two]))
  have hp := P_pos n hs
  have hd := sub_pos.mpr h.lt
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*b*((1-q)*H)*P n s by positivity),
    mul_le_mul_of_nonneg_right h.tail hH.le]

#print axioms rate_exists
#print axioms Rate.cost

end NonLocalLib.Application.F4.Weak
