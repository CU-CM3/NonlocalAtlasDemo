module

public import NonLocalLib.Application.H7SideTickCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single exponential memory and its cell integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}
variable {j : ℝ}

def relax (s : ℝ) := (exp s-1)⁻¹

def memory (x : ℂ) (s : ℝ) := (x⁻¹+((s⁻¹:ℝ):ℂ))⁻¹

def sampled (x : ℂ) (s : ℝ) := ((tick x)⁻¹+1+(relax s:ℂ))⁻¹

theorem relax_pos (hs : 0 < s) : 0 < relax s :=
  inv_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr hs))

theorem relax_error (hs : 0 < s) : |1+relax s-s⁻¹| ≤ 1 := by
  have p := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have q : relax s ≤ s⁻¹ := inv_anti₀ hs (by linarith [add_one_le_exp s])
  have g := Real.add_one_le_exp (-s)
  rw [exp_neg] at g
  have e : 0 ≤ 1+relax s-s⁻¹ := by
    unfold relax
    field_simp
    nlinarith [(le_div_iff₀ (exp_pos s)).mp (by rw [one_div];exact g : -s+1 ≤ 1/exp s)]
  rw [abs_of_nonneg e]
  linarith

namespace Cone

theorem nz (h : Cone d j x) (ht : 0 < t) : x + (t:ℂ) ≠ 0 := by
  intro e
  have u := congrArg Complex.im e
  have v := congrArg Complex.re e
  simp only [Complex.add_im,Complex.ofReal_im,Complex.zero_im,add_zero] at u
  simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at v
  have q := h.lower
  rw [u,mul_zero,mul_zero,add_zero] at q
  linarith

theorem norm_move (h : Cone d j x) (hj : |j| = 1) (_hd : 0 ≤ d) (hd' : d ≤ 1)
    (ht : 0 ≤ t) : ‖x‖ ≤ 3 * ‖x + (t:ℂ)‖ := by
  let u := x + (t:ℂ)
  have hi : |x.im| ≤ ‖u‖ := by simpa [u] using Complex.abs_im_le_norm u
  have hr : x.re+t ≤ ‖u‖ := by
    simpa [u] using (le_abs_self u.re).trans (Complex.abs_re_le_norm u)
  have q := h.lower
  rw [h.nonneg hj] at q
  have r := norm_sub_le u (t:ℂ)
  rw [show u-(t:ℂ) = x from add_sub_cancel_right _ _,Complex.norm_of_nonneg ht] at r
  change ‖x‖ ≤ 3 * ‖u‖
  linarith [mul_le_mul_of_nonneg_right hd' (abs_nonneg x.im)]

theorem shrink (h : Cone (d/2) j x) (hd : 0 ≤ d) : Cone d j x :=
  ⟨h.side,by linarith [h.lower,mul_nonneg hd h.side]⟩

theorem magnitude (h : Cone d j x) (hj : |j| = 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hs : 0 < s) (hn : x ≠ 0) : ‖memory x s‖ ≤ 3*‖x‖ := by
  have g := h.inv.norm_move (by simpa using hj) hd hd' (inv_pos.mpr hs).le
  have p := norm_pos_iff.mpr (h.inv.nz (inv_pos.mpr hs))
  rw [norm_inv] at g
  rw [memory,norm_inv,inv_le_iff_one_le_mul₀ p]
  have y := (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)).mp g
  linarith

end Cone

end NonLocalLib.Application.H7.OneSided
