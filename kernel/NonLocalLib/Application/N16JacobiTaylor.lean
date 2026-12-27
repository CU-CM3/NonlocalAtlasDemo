module

public import NonLocalLib.Application.N16JacobiHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remainders on positive intervals and across zero
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}
variable {A B M C H L : ℝ} {F D : ℝ → ℝ}

theorem control_positive (hs : 0 < s) (hl : s < 1) (p b : ℝ) (ha : 0 < a) :
    ∃ C L, Control s p a b C L := by
  obtain ⟨C,hC,hv⟩ := lip_control hs hl
    (D:=fun x => (p-1)*posPow (p-1-1) x)
    (fun _ hx => posPow_deriv_pos (p-1) (ha.trans_le hx.1))
    (continuousOn_const.mul (power_cont _ ha b))
  exact ⟨C,make_control (fun _ hx => posPow_deriv_pos p (ha.trans_le hx.1))
    (power_cont _ ha _) hC hv⟩

theorem control_high (hs : 0 < s) (hl : s < 1) (a b : ℝ) (j : ℕ) :
    ∃ C L, Control s (s+(j:ℝ)+1) a b C L := by
  have hp : 1 < s+(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hc := (posPow_cont (sub_pos.mpr hp)).continuousOn (s:=Icc a b)
  have hd := fun x (_ : x ∈ Icc a b) => posPow_deriv hp x
  by_cases hj : j = 0
  · refine ⟨1,make_control hd hc zero_le_one ?_⟩
    intro x _ y _ _
    simpa only [hj,Nat.cast_zero,add_zero,add_sub_cancel_right,one_mul] using power_diff hs hl x y
  have hp' : 1 < s+(j:ℝ)+1-1 := by
    have : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    linarith
  obtain ⟨C,hC,hv⟩ := lip_control hs hl (fun x (_ : x ∈ Icc a b) => posPow_deriv hp' x)
    (continuousOn_const.mul (posPow_cont (sub_pos.mpr hp')).continuousOn)
  exact ⟨C,make_control hd hc hC hv⟩

theorem Control.taylor (hc : Control s p a b C L) (hs : 0 < s) (hp : 0 < p)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hd : |y-x| ≤ 1) :
    |posPow p y - posPow p x - p*posPow (p-1) x*(y-x)| ≤ p*C*|y-x|^s*|y-x| := by
  let F := fun z => posPow p z - p*posPow (p-1) x*z
  have hf (z : ℝ) (hz : z ∈ uIcc y x) :
      HasDerivAt F (p*(posPow (p-1) z-posPow (p-1) x)) z := by
    convert (hc.derivative z (uIcc_subset_Icc hy hx hz)).sub
      ((hasDerivAt_id' z).const_mul (p*posPow (p-1) x)) using 1
    ring
  have hC := hc.nonneg
  have hb (z : ℝ) (hz : z ∈ uIcc y x) : ‖deriv F z‖ ≤ p*C*|y-x|^s := by
    have hu := Real.dist_le_of_mem_uIcc hz right_mem_uIcc
    simp only [Real.dist_eq] at hu
    rw [(hf z hz).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos hp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact (hc.variation _ (uIcc_subset_Icc hy hx hz) _ hx (hu.trans hd)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hu hs.le) hC)
  have h := (convex_uIcc y x).norm_image_sub_le_of_norm_deriv_le
    (fun _ hz => (hf _ hz).differentiableAt) hb right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  rwa [show posPow p y - posPow p x - p*posPow (p-1) x*(y-x) = F y-F x by unfold F;ring]

end NonLocalLib.Application.N16.Jacobi
