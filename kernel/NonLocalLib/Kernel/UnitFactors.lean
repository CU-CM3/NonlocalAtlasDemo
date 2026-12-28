module

public import NonLocalLib.Kernel.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Sequential lower and upper bounds survive asymptotically unit factors -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Gamma
open Filter Topology

open scoped ENNReal

variable {a b c : ℕ → ℝ} {L : ℝ≥0∞}

theorem factor_limit (hc : Tendsto c atTop (𝓝 1)) {z : ℝ≥0∞} (hz : z ≠ ∞) :
    Tendsto (fun n => ENNReal.ofReal (c n) * z) atTop (𝓝 z) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hc.mul_const z.toReal)
  rw [one_mul,ENNReal.ofReal_toReal hz] at h
  refine h.congr' ?_
  filter_upwards [hc.eventually (lt_mem_nhds zero_lt_one)] with n hn
  simp only [Function.comp_apply,ENNReal.ofReal_mul hn.le,ENNReal.ofReal_toReal hz]

theorem factor_lower (hc : Tendsto c atTop (𝓝 1))
    (ha : L ≤ liminf (fun n => ENNReal.ofReal (a n)) atTop)
    (hb : ∀ᶠ n in atTop, c n * a n ≤ b n) :
    L ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop := by
  rw [le_liminf_iff] at ha ⊢
  intro y hy
  obtain ⟨z,hz,hl⟩ := exists_between hy
  have ht := factor_limit hc (ne_of_lt (lt_of_lt_of_le hl le_top))
  filter_upwards [hc.eventually (lt_mem_nhds zero_lt_one),ht.eventually (lt_mem_nhds hz),
    ha z hl,hb] with n hp h₁ h₂ h₃
  apply h₁.trans_le
  have h₄ := ENNReal.ofReal_le_ofReal h₃
  rw [ENNReal.ofReal_mul hp.le] at h₄
  exact (mul_le_mul_right h₂.le _).trans h₄

theorem factor_upper (hc : Tendsto c atTop (𝓝 1))
    (ha : limsup (fun n => ENNReal.ofReal (a n)) atTop ≤ L)
    (hb : ∀ᶠ n in atTop, b n ≤ c n * a n) :
    limsup (fun n => ENNReal.ofReal (b n)) atTop ≤ L := by
  rw [limsup_le_iff] at ha ⊢
  intro y hy
  obtain ⟨z,hl,hz⟩ := exists_between hy
  have ht := factor_limit hc (ne_of_lt (lt_of_lt_of_le hz le_top))
  filter_upwards [hc.eventually (lt_mem_nhds zero_lt_one),ht.eventually (gt_mem_nhds hz),
    ha z hl,hb] with n hp h₁ h₂ h₃
  apply lt_of_le_of_lt _ h₁
  have h₄ := ENNReal.ofReal_le_ofReal h₃
  rw [ENNReal.ofReal_mul hp.le] at h₄
  exact h₄.trans (mul_le_mul_right h₂.le _)

#print axioms factor_lower
#print axioms factor_upper
end NonLocalLib.Kernel.Gamma
