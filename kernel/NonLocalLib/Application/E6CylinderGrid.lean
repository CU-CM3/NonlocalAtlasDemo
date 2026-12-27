module

public import NonLocalLib.Application.E6CylinderResolver
public import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative comparison on unrelated cylinder time grids
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open E6Mild E6StepMoment E6EulerGrid E6EulerConvergence E6EulerContinuity
open NonLocalLib.Kernel ContractiveExtension

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {J : Resolver ν}
    {h k r : ℝ} {t : ℝ≥0}

theorem Compare.order_iter (hJ : Compare J) (hh : 0 < h)
    (f g : bounded ν) (i : ℕ) :
    directed ((J h)^[i] f).val ((J h)^[i] g).val ≤ directed f.val g.val := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (hJ.order h hh _ _).trans ih

theorem Compare.close (hJ : Compare J) (hh : 0 < h)
    (f g : bounded ν) (i : ℕ) :
    dist ((J h)^[i] f).val ((J h)^[i] g).val ≤ dist f.val g.val := by
  rw [ContractiveExtension.split,ContractiveExtension.split]
  exact add_le_add (hJ.order_iter hh f g i) (hJ.order_iter hh g f i)

theorem Compare.cap (hJ : Compare J) (hh : 0 < h)
    (f : bounded ν) {B : ℝ} (hB : 0 ≤ B) (hb : Cap ν f.val B) (i : ℕ) :
    Cap ν ((J h)^[i] f).val B := by
  induction i with
  | zero => exact hb
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hJ.bound h hh _ _ hB ih

theorem Compare.rectangle (hJ : Compare J) (hh : 0 < h) (hk : 0 < k) (u v : bounded ν) :
    dist (J h u).val (J k v).val ≤
      h/(h+k)*dist (J h u).val v.val + k/(h+k)*dist u.val (J k v).val := by
  let a := h/(h+k)
  let b := k/(h+k)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a+b = 1 := by unfold a b; rw [← add_div,div_self (by positivity)]
  refine (hJ.change h k hh hk b a hb (by unfold a b; ring) u v).trans ?_
  simp only [dist_eq_norm,mixed,show 1-b=a by linarith only [hab],
    show 1-a=b by linarith only [hab]]
  rw [show a • (J h u).val+b • u.val-(b • (J k v).val+a • v.val) =
    a • ((J h u).val-v.val) + b • (u.val-(J k v).val) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le]

theorem Compare.first (hJ : Compare J) (hh : 0 < h) (hr : 0 < r) (f : bounded ν) :
    dist (J h (J r f)).val (J r f).val ≤ h * (dist (J r f).val f.val / r) := by
  refine (hJ.change h r hh hr 1 (h/r) one_pos
    (by rw [one_mul,div_mul_cancel₀ _ hr.ne']) (J r f) f).trans ?_
  rw [dist_eq_norm,dist_eq_norm,mixed,mixed,sub_self,zero_smul,zero_add,one_smul,
    show (J r f).val - ((1-h/r) • (J r f).val + (h/r) • f.val) =
      (h/r) • ((J r f).val-f.val) by module,norm_smul,Real.norm_of_nonneg (div_pos hh hr).le]
  exact le_of_eq (by ring)

theorem Compare.along (hJ : Compare J) (hh : 0 < h) (hr : 0 < r) (f : bounded ν) (i : ℕ) :
    dist ((J h)^[i] (J r f)).val (J r f).val ≤ (i:ℝ)*h*(dist (J r f).val f.val/r) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    apply (dist_triangle _ (J h (J r f)).val _).trans
    have hl := hJ.close hh ((J h)^[i] (J r f)) (J r f) 1
    exact (add_le_add (hl.trans ih) (hJ.first hh hr f)).trans_eq (by ring)

theorem Compare.square (hJ : Compare J) (hh : 0 < h) (hk : 0 < k) (hr : 0 < r)
    (f : bounded ν) (i j : ℕ) :
    dist ((J h)^[i] (J r f)).val ((J k)^[j] (J r f)).val ^ 2 ≤
      variance h k (i*h) (j*k) * (dist (J r f).val f.val / r)^2 := by
  induction i generalizing j with
  | zero =>
    rw [Function.iterate_zero_apply,dist_comm,Nat.cast_zero,zero_mul,variance,
      zero_sub,neg_sq,zero_mul,add_zero]
    apply (pow_le_pow_left₀ dist_nonneg (hJ.along hk hr f j) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  | succ i ih =>
    induction j with
    | zero =>
      rw [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,variance,
        sub_zero,zero_mul,add_zero]
      apply (pow_le_pow_left₀ dist_nonneg (hJ.along hh hr f (i+1)) 2).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    | succ j hj =>
      have hi := ih (j+1)
      rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul] at hj hi
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
      exact combine hh hk dist_nonneg (hJ.rectangle hh hk _ _) hj hi

#print axioms Compare.square

end NonLocalLib.Application.E6Cylinder
