module

public import NonLocalLib.Application.H3FifthCloseScale
public import NonLocalLib.Application.H3FifthAbsorb

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Transfer outside-set control to every pair of integer scales
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Variation
open Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}

theorem Pointwise.transfer [SecondCountableTopology (E →L[ℝ] E)]
    (h : Pointwise B K) (hC : 1 ≤ C) (ha : 0 < a) (ha' : a ≤ 1/4)
    {D : ℝ} (hb : ∀ r ∈ Icc (1:ℝ) C, ‖K r‖ ≤ D) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n → (n:ℝ) ≤ C*m →
      ‖ratio (fun n => B n) n m - K ((n:ℝ)/m)‖ ≤ 4*a*(D+1) := by
  obtain ⟨d,hd,ht⟩ := nearby h.continuous hC ha
  obtain ⟨S,hs,hS⟩ := h.uniform hd.1 ha (2*C)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hS
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with m hm hm'
  intro n hn hn'
  have hp : (0:ℝ) < m := by exact_mod_cast hm'
  let r := (n:ℝ)/m
  have hr : r ∈ Icc (1:ℝ) C := by
    rw [mem_Icc,le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
    exact ⟨by exact_mod_cast hn,hn'⟩
  obtain ⟨t,ht',hs₁,hs₂⟩ := overlap hd.1 hs hr.1
  have h₁ : t ≤ 2 := by linarith [ht'.2,hd.2]
  apply absorption ha ha' (hb r hr) (T := atScale B n t)
  · have h₂ := ht 1 ⟨le_rfl,hC⟩ t ht'
    rw [one_mul,h.one] at h₂
    have h₃ := hM n (hm.trans hn) t ⟨ht'.1,by linarith⟩ hs₁
    exact (norm_sub_le_norm_sub_add_norm_sub _ (K t) _).trans (by linarith)
  rw [identity B hm' n t]
  have h₂ := ht r hr t ht'
  have h₃ := hM m hm (r*t) ⟨one_le_mul_of_one_le_of_one_le hr.1 ht'.1,by
    rw [mul_comm]
    exact mul_le_mul h₁ hr.2 (zero_le_one.trans hr.1) zero_le_two⟩ hs₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (K (r*t)) _).trans (by linarith)

#print axioms Pointwise.transfer

end Variation

end NonLocalLib.Application.H3Fifth
