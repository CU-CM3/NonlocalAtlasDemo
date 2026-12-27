module

public import NonLocalLib.Application.F5LimitImprovement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the height of a chord at two dyadic scales
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {N k : ℕ} {v : ℕ → Space n}

def cost (α : ℝ) := 8/(1-(2:ℝ)^(-α))

theorem factor_lt (ha : 0 < α) : (2:ℝ)^(-α) < 1 := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) ha)

theorem cost_pos (ha : 0 < α) : 0 < cost α :=
  div_pos (by norm_num) (sub_pos.mpr (factor_lt ha))

theorem amp_drop (ha : 0 < α) (i : ℕ) :
    cost α * (amplitude α i - amplitude α (i+1)) = 8 * amplitude α i := by
  have hh := sub_pos.mpr (factor_lt ha)
  unfold cost amplitude
  rw [pow_succ]
  field_simp

theorem amp_anti (ha : 0 < α) : Antitone (amplitude α) :=
  antitone_nat_of_succ_le fun i => by
    unfold amplitude
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (factor_lt ha).le

theorem rad_pos (i : ℕ) : 0 < radius i := by unfold radius; positivity

theorem rad_half (i : ℕ) : radius (i+1) = radius i/2 := by
  unfold radius
  rw [pow_succ]
  field_simp

theorem band_anti (ha : 0 < α) : Antitone (width α) := by
  intro i j h
  have hr : Antitone radius := antitone_nat_of_succ_le fun k => by
    rw [rad_half]; linarith [rad_pos k]
  exact mul_le_mul (hr h) (amp_anti ha h) (amp_pos α j).le (rad_pos i).le

theorem at_unit (h : slab E e (radius i) (width α i)) :
    slab (((2:ℝ)^i) • E) e 1 (amplitude α i) := by
  refine ⟨h.1,fun x hx hr => ?_⟩
  have hi : 0 < (2:ℝ)^i := by positivity
  rw [edge_dilate hi,mem_smul_set_iff_inv_smul_mem₀ hi.ne'] at hx
  have h₁ := h.2 _ hx (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_right (by positivity) hr)
  rw [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hi)] at h₁
  exact le_of_mul_le_mul_left h₁ (inv_pos.mpr hi)

theorem at_half (h : slab E e (radius (i+1)) (width α (i+1))) :
    slab (((2:ℝ)^i) • E) e (1/2) (amplitude α (i+1)/2) := by
  refine ⟨h.1,fun x hx hr => ?_⟩
  have hi : 0 < (2:ℝ)^i := by positivity
  rw [edge_dilate hi,mem_smul_set_iff_inv_smul_mem₀ hi.ne'] at hx
  have h₁ := h.2 _ hx (by
    rw [rad_half,norm_smul,Real.norm_of_nonneg (by positivity),radius]
    simpa only [← mul_div_assoc,mul_one] using mul_lt_mul_of_pos_left hr (inv_pos.mpr hi))
  rw [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hi),width,rad_half,radius] at h₁
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hi)
  exact h₁.trans_eq (by ring)

end NonLocalLib.Application.F5.Chart
