module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasConsistency
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# G8 · Second order expansion on an open ball
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {x : Vec d} {v φ f γ : Vec d → ℝ} {h δ K : ℝ}
    {A L R T J U F D₁ : ℝ}

theorem segment (hh : 0 < h) {z : Vec d} (hz : ‖z‖ < 2)
    {r : ℝ} (hr : r ∈ Icc 0 h) : x+r • z ∈ ball x (2*h) := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.1,mul_comm 2]
  exact (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg z)).trans_lt
    (mul_lt_mul_of_pos_left hz hh)

theorem taylor (hh : 0 < h) (hu : ContDiffOn ℝ 2 v (ball x (2*h)))
    {z : Vec d} (hz : ‖z‖ < 2) :
    ∃ t ∈ Ioo (0:ℝ) h, v (x+h • z)-v x =
      h*D v x z + h^2*H v (x+t • z) z z/2 := by
  let y := fun t : ℝ => x + t • z
  have hp (t : ℝ) : HasDerivAt y z t := by
    simpa [y] using (((hasDerivAt_id' t).smul_const z).const_add x)
  let w := fun t => v (y t)-t*D v x z
  let g := fun t => D v (y t) z
  have hu' (t : ℝ) (ht : t ∈ Icc 0 h) : ContDiffAt ℝ 2 v (y t) :=
    hu.contDiffAt (isOpen_ball.mem_nhds (segment hh hz ht))
  have hw (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt w (g t-D v x z) t := by
    have hv : HasDerivAt (fun s => v (y s)) (g t) t :=
      ((hu' t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hp t)
    simpa only [one_mul] using! hv.sub ((hasDerivAt_id' t).mul_const (D v x z))
  have hg (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt g (H v (y t) z z) t := by
    have hd : ContDiffAt ℝ 1 (D v) (y t) := (hu' t ht).fderiv_right (by norm_num)
    have hv : HasDerivAt (fun s => D v (y s)) (H v (y t) z) t :=
      (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hp t)
    simpa only [map_zero,add_zero] using hv.clm_apply (hasDerivAt_const t z)
  have hsq (t : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  obtain ⟨r,hr,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope w
    (fun t => g t-D v x z) hh (fun t ht => (hw t ht).continuousAt.continuousWithinAt)
    (fun t ht => hw t (Ioo_subset_Icc_self ht)) (fun t => t^2) (fun t => 2*t)
    (by fun_prop) (fun t _ => hsq t)
  have hu'' : Icc (0:ℝ) r ⊆ Icc (0:ℝ) h := Icc_subset_Icc_right hr.2.le
  obtain ⟨t,ht,he'⟩ := exists_hasDerivAt_eq_slope g (fun t => H v (y t) z z) hr.1
    (fun t ht => (hg t (hu'' ht)).continuousAt.continuousWithinAt)
    (fun t ht => hg t (hu'' (Ioo_subset_Icc_self ht)))
  refine ⟨t,⟨ht.1,ht.2.trans hr.2⟩,?_⟩
  simp only [w,g,y,zero_smul,add_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0)] at he he'
  rw [eq_div_iff hr.1.ne'] at he'
  rw [← he'] at he
  apply mul_right_cancel₀ hr.1.ne'
  linarith only [he]

end NonLocalLib.Application.G8.Debias
