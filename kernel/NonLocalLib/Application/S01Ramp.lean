module

public import NonLocalLib.Application.S01
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · a two-scale model for a linear ramp

For displacements no longer than one mesh cell, the constant
cell approximation of a ramp crosses at most one interface.
Integrate the squared increment over a reference cell, then
divide by its length to get energy per unit length.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace NonLocalLib.Application.S01.Ramp

def constantCell (h r : ℝ) :=
  ∫ x in (0:ℝ)..h, (h*jump (x+r-h) - h*jump (x-h))^2

def linearCell (h r : ℝ) :=
  ∫ x in (0:ℝ)..h, ((x+r)-x)^2

def averaged (cell : ℝ → ℝ → ℝ) (h δ : ℝ) :=
  3/(δ^3*h) * ∫ r in (0:ℝ)..δ, cell h r

variable {r h δ : ℝ}

theorem crossing_length (hr : 0 ≤ r) (ht : r ≤ h) :
    constantCell h r = h^2 * r := by
  have eq : (fun x => (h*jump (x+r-h) - h*jump (x-h))^2) =
      (Ioc (h-r) h).indicator (fun _ => h^2) := by
    funext x
    by_cases hx : x ≤ h
    · have h₀ := sub_nonpos.mpr hx
      by_cases k : x+r ≤ h
      · have hn : x ∉ Ioc (h-r) h := fun i => by linarith [i.1]
        simp [jump,h₀,sub_nonpos.mpr k,indicator_of_notMem hn]
      · have hi : x ∈ Ioc (h-r) h := ⟨by linarith,hx⟩
        simp [jump,h₀,show ¬ x+r-h ≤ 0 by linarith,indicator_of_mem hi]
    · have h₀ : ¬x-h ≤ 0 := by linarith
      have h₁ : ¬x+r-h ≤ 0 := by linarith
      simp [jump,h₀,h₁,hx]
  have sub : Ioc (h-r) h ⊆ Ioc 0 h := Ioc_subset_Ioc (by linarith) le_rfl
  unfold constantCell
  rw [eq,intervalIntegral.integral_of_le (hr.trans ht),
    integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left sub,←intervalIntegral.integral_of_le (by linarith : h-r ≤ h),
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem constant_energy (hd : 0 < δ) (small : δ ≤ h) :
    averaged constantCell h δ = 3*h/(2*δ) := by
  have hh := hd.trans_le small
  have e : EqOn (constantCell h) (fun r => h^2*r) (uIcc 0 δ) := by
    rw [uIcc_of_le hd.le]
    exact fun _ hr => crossing_length hr.1 (hr.2.trans small)
  unfold averaged
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_const_mul,integral_id]
  field_simp
  ring

theorem linear_energy (hd : 0 < δ) (hh : 0 < h) :
    averaged linearCell h δ = 1 := by
  have e : linearCell h = fun r => h*r^2 := by
    funext r
    simp [linearCell,intervalIntegral.integral_const,smul_eq_mul]
  unfold averaged
  rw [e,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  field_simp

-- claim: S01-result-2@1
/-- A model for the distinction in the abstract. With a normalized
constant kernel at δ = h², the staircase approximations of a ramp
have divergent energy per unit length, while the linear profile
has unit energy. This calculation does not assert the paper's
general compatibility theorem or a sharp mesh criterion. -/
theorem separation :
    Tendsto (fun h : ℝ => averaged constantCell h (h^2)) (𝓝[>] 0) atTop ∧
    (∀ h : ℝ, 0 < h → averaged linearCell h (h^2) = 1) := by
  refine ⟨?_,fun h hh => linear_energy (sq_pos_of_pos hh) hh⟩
  have hlim := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
    (show (0:ℝ) < 3/2 by norm_num)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with h hh h'
  change 0 < h at hh
  change h < 1 at h'
  rw [constant_energy (sq_pos_of_pos hh) (by nlinarith)]
  field_simp

#print axioms separation
end NonLocalLib.Application.S01.Ramp
