module

public import NonLocalLib.Application.E6EulerComparison
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E6 · A quadratic error on a rectangle of backward Euler steps

For data in the range of a single resolvent the endpoint error is
bounded by the difference of the grid times plus their two variances.
The estimate compares unrelated step sizes and does not require time
regularity of a continuous solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerGrid
open MeasureTheory Filter Real Topology E6Mild E6EulerComparison
open NonLocalLib.Kernel.ContractiveExtension
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m h k r : ℝ} {J : Resolver μ}

def variance (h k x y : ℝ) := (x-y)^2 + x*h + y*k

theorem combine (hh : 0 < h) (hk : 0 < k) {u v w D x y : ℝ} (hw : 0 ≤ w)
    (hw' : w ≤ h/(h+k)*u + k/(h+k)*v)
    (hu : u^2 ≤ variance h k (x+h) y * D^2)
    (hv : v^2 ≤ variance h k x (y+k) * D^2) :
    w^2 ≤ variance h k (x+h) (y+k) * D^2 := by
  let a := h/(h+k)
  let b := k/(h+k)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a+b = 1 := by unfold a b; rw [← add_div,div_self (by positivity)]
  have hj : (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
    have hh' := mul_nonneg (mul_pos ha hb).le (sq_nonneg (u-v))
    have he : a*u^2 + b*v^2 - (a*u+b*v)^2 = a*b*(u-v)^2 := by
      rw [show b=1-a by linarith only [hab]]
      ring
    exact sub_nonneg.mp (he.symm ▸ hh')
  apply (pow_le_pow_left₀ hw hw' 2).trans
  apply hj.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hu ha.le)
    (mul_le_mul_of_nonneg_left hv hb.le)).trans
  apply le_of_eq
  have hpos := add_pos hh hk
  unfold variance a b
  field_simp
  ring

theorem square (hm : 0 < m) (hJ : Stationary μ κ m J)
    (hh : 0 < h) (hk : 0 < k) (hr : 0 < r) (f : bounded μ) (i j : ℕ) :
    dist ((J h)^[i] (J r f)).val ((J k)^[j] (J r f)).val ^ 2 ≤
      variance h k (i*h) (j*k) * (dist (J r f).val f.val / r)^2 := by
  induction i generalizing j with
  | zero =>
    rw [Function.iterate_zero_apply,dist_comm,Nat.cast_zero,zero_mul,variance,
      zero_sub,neg_sq,zero_mul,add_zero]
    apply (pow_le_pow_left₀ dist_nonneg (along hm hJ hk hr f j) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  | succ i ih =>
    induction j with
    | zero =>
      rw [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,variance,
        sub_zero,zero_mul,add_zero]
      apply (pow_le_pow_left₀ dist_nonneg (along hm hJ hh hr f (i+1)) 2).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    | succ j hj =>
      have hi := ih (j+1)
      rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul] at hj hi
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
      exact combine hh hk dist_nonneg (rectangle hm hJ hh hk _ _) hj hi

theorem width_pos {t : ℝ≥0} (ht : 0 < t) (n : ℕ) : 0 < width t n :=
  div_pos (NNReal.coe_pos.mpr ht) (by positivity)

theorem exact_time (t : ℝ≥0) (n : ℕ) : ((n+1:ℕ):ℝ) * width t n = (t:ℝ) := by
  rw [width,Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]

theorem width_zero (t : ℝ≥0) : Tendsto (width t) atTop (𝓝 0) := by
  unfold width
  simpa only [mul_one_div,mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t:ℝ)

def run (J : Resolver μ) (t : ℝ≥0) (n : ℕ) (f : bounded μ) :=
  ((J (width t n))^[n+1] f).val

theorem cauchy (hm : 0 < m) (hJ : Stationary μ κ m J)
    {t : ℝ≥0} (ht : 0 < t) (hr : 0 < r) (f : bounded μ) :
    CauchySeq (fun n => run J t n (J r f)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let D := dist (J r f).val f.val / r
  have hv : Tendsto (fun n => (t:ℝ)*width t n*D^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((width_zero t).const_mul (t:ℝ)).mul_const (D^2)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hv.eventually (gt_mem_nhds (show (0:ℝ) < ε^2/2 by positivity)))
  refine ⟨N,?_⟩
  intro i hi j hj
  have h := square hm hJ (width_pos ht i) (width_pos ht j) hr f (i+1) (j+1)
  rw [exact_time,exact_time,variance,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,
    add_mul] at h
  have h₁ : dist (run J t i (J r f)) (run J t j (J r f)) ^ 2 < ε^2 :=
    h.trans_lt (by unfold D at hN; linarith only [hN i hi,hN j hj])
  exact lt_of_not_ge (fun hh => h₁.not_ge (pow_le_pow_left₀ hε.le hh 2))

#print axioms cauchy

end NonLocalLib.Application.E6EulerGrid
