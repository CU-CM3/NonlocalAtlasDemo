module

public import NonLocalLib.Application.H9ContinueErrorMatching
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The uncorrected first wave mode for the order-two endpoint
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

theorem wave_two_polynomial (hz : z ≠ 1) :
    defect 2 1 (waveMoment 2 1 0) z = (1-z)^2*((z-4)/4) := by
  rw [defect,pow_one,waveMoment,moment_one hz,correction_starting]
  simp only [Nat.factorial_one,Nat.cast_one,div_one,startingPart,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,add_zero]
  norm_num [bdf,sum_range_succ]
  field_simp [sub_ne_zero.mpr hz.symm]
  ring

theorem wave_two_defect : atOne 2 (defect 2 1 (waveMoment 2 1 0)) := by
  refine ⟨1,zero_lt_one,?_⟩
  have hc : Continuous (fun z : ℂ => ‖(z-4)/4‖) := by fun_prop
  have hh : ‖((1:ℂ)-4)/4‖ < 1 := by
    rw [show ((1:ℂ)-4)/4 = (-3)/4 by norm_num,Complex.norm_div,norm_neg]
    norm_num
  filter_upwards [self_mem_nhdsWithin,
    (hc.continuousWithinAt (x := 1) (s := {(1:ℂ)}ᶜ)).tendsto.eventually (gt_mem_nhds hh)]
    with z hz he
  rw [wave_two_polynomial hz,Complex.norm_mul,norm_pow,one_mul]
  exact mul_le_of_le_one_right (by positivity) (le_of_lt he)

def initialCorrection (k : ℕ) (b : ℕ → ℕ → ℂ) := if k = 2 then 0 else b 1

theorem first_wave_match {u₀ : ℕ → ℂ} {b : ℕ → ℕ → ℂ}
    (hk : 2 ≤ k) (h₃₀ : atOne k (fun z => mu k u₀ z - 1))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j))) :
    EqOn (waveMoment k 1 (initialCorrection k b)) (correctedConstant k u₀) {(1:ℂ)}ᶜ := by
  have h₁ : 1 ≤ k := by omega
  apply forcing_match h₁ h₃₀
  rw [initialCorrection]
  split
  next h => rw [h]; exact wave_two_defect
  next h => exact (h₃₂ 1 le_rfl (by omega)).clear h₁ h₁

#print axioms first_wave_match

end NonLocalLib.Application.H9Continue
