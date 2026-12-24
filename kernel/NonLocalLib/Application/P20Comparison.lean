module

public import NonLocalLib.Application.P20Energy
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P20.State

/-!
# P20 · Scalar comparison without differentiating discontinuous fields

U(t) = ‖u(0)‖ + ∫₀ᵗ ‖v(s)‖ ds dominates ‖u(t)‖. The true potential
at time t is estimated by its initial value and a polynomial increment
from ‖u(0)‖ to U(t). Only this smooth majorant has to be differentiated.
-/

structure Envelope (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (T A B : ℝ) where
  u : ℝ → X
  v : ℝ → X
  a : ℝ → X
  b : ℝ → X
  P : ℝ → ℝ
  p : 0 ≤ P 0
  hA : 0 ≤ A
  hB : 0 ≤ B
  du : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (v s) (Icc 0 T) s
  dv : ∀ s ∈ Icc 0 T, HasDerivWithinAt v (a s) (Icc 0 T) s
  ca : ContinuousOn a (Icc 0 T)
  cb : ContinuousOn b (Icc 0 T)
  acc : ∀ s ∈ Icc 0 T, ‖a s - b s‖ ≤ A + B*‖u s‖
  growth : ∀ s ∈ Icc 0 T, P s - P 0 ≤
    A*‖u s-u 0‖ + B/2 * (‖u s‖ + ‖u 0‖) * ‖u s-u 0‖

end NonLocalLib.Application.P20.State

namespace NonLocalLib.Application.P20.State.Envelope

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T A B t : ℝ} (H : Envelope X T A B)

def U (t : ℝ) := ‖H.u 0‖ + ∫ s in (0:ℝ)..t, ‖H.v s‖

def R (q t : ℝ) := ‖H.v t‖^2 / 2 + H.P 0 + A * (H.U t - ‖H.u 0‖) +
  B/2 * (H.U t ^ 2 - ‖H.u 0‖^2) + q/2 * H.U t ^ 2

def rate (q t : ℝ) := ⟪H.v t,H.a t⟫ + A * ‖H.v t‖ +
  B*H.U t*‖H.v t‖ + q*H.U t*‖H.v t‖

theorem cv : ContinuousOn H.v (Icc 0 T) := fun x h => (H.dv x h).continuousWithinAt

theorem dU (ht : t ∈ Icc 0 T) : HasDerivWithinAt H.U ‖H.v t‖ (Icc 0 T) t := by
  let _ : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have i : IntervalIntegrable (fun s => ‖H.v s‖) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact H.cv.norm.mono (Icc_subset_Icc_right ht.2)
  exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
    i (H.cv.norm.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (H.cv.norm _ ht)).const_add _

theorem cU : ContinuousOn H.U (Icc 0 T) := fun _ h => (H.dU h).continuousWithinAt

theorem dR (q : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (H.R q) (H.rate q t) (Icc 0 T) t := by
  have i := H.dU ht
  have a := (((H.dv t ht).norm_sq.div_const 2).add_const (H.P 0)).add
    ((i.sub_const ‖H.u 0‖).const_mul A)
  have j := (a.add (((i.pow 2).sub_const (‖H.u 0‖^2)).const_mul (B/2))).add
    ((i.pow 2).const_mul (q/2))
  convert j using 1
  · rfl
  unfold rate
  norm_num
  ring

theorem cRate (q : ℝ) : ContinuousOn (H.rate q) (Icc 0 T) :=
  (((H.cv.inner H.ca).add (continuousOn_const.mul H.cv.norm)).add
    ((continuousOn_const.mul H.cU).mul H.cv.norm)).add
    ((continuousOn_const.mul H.cU).mul H.cv.norm)

theorem lower (ht : t ∈ Icc 0 T) : ‖H.u 0‖ ≤ H.U t :=
  le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _)

theorem pos (ht : t ∈ Icc 0 T) : 0 ≤ H.U t := (norm_nonneg _).trans (H.lower ht)

theorem controls (q : ℝ) (ht : t ∈ Icc 0 T) :
    ‖H.v t‖^2 / 2 + q/2 * H.U t ^ 2 ≤ H.R q t := by
  have p := mul_nonneg H.hA (sub_nonneg.mpr (H.lower ht))
  have b := mul_nonneg (div_nonneg H.hB (by norm_num : (0:ℝ) ≤ 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (H.lower ht) 2))
  unfold R
  linarith only [H.p,p,b]

variable [CompleteSpace X]

theorem displacement (ht : t ∈ Icc 0 T) : ‖H.u t-H.u 0‖ ≤ H.U t - ‖H.u 0‖ := by
  have h : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn H.u (Icc 0 t) :=
    fun s hs => (H.du s (h hs)).continuousWithinAt.mono h
  have i : IntervalIntegrable H.v volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact H.cv.mono h
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc
    (fun s hs => (H.du s (h (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) i
  rw [← e,U,add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_integral_norm ht.1

theorem upper (ht : t ∈ Icc 0 T) : ‖H.u t‖ ≤ H.U t := by
  have := H.displacement ht
  linarith only [this,norm_le_norm_sub_add (H.u t) (H.u 0)]

theorem dominates {q : ℝ} (hq : 0 ≤ q) (ht : t ∈ Icc 0 T) :
    ‖H.v t‖^2 / 2 + H.P t + q/2 * ‖H.u t‖^2 ≤ H.R q t := by
  have a := mul_le_mul_of_nonneg_left (H.displacement ht) H.hA
  have b := mul_le_mul_of_nonneg_left
    (mul_le_mul (add_le_add (H.upper ht) le_rfl) (H.displacement ht) (norm_nonneg _)
      (add_nonneg (H.pos ht) (norm_nonneg (H.u 0)))) (div_nonneg H.hB (by norm_num : (0:ℝ) ≤ 2))
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (H.upper ht) 2)
    (div_nonneg hq (by norm_num : (0:ℝ) ≤ 2))
  unfold R
  linarith only [H.growth t ht,a,b,e]

theorem production (q : ℝ) (ht : t ∈ Icc 0 T) :
    H.rate q t ≤ (‖H.b t‖ + 2*A)*‖H.v t‖ + (2*B+q)*H.U t*‖H.v t‖ := by
  have a := (norm_le_norm_sub_add (H.a t) (H.b t)).trans
    (add_le_add ((H.acc t ht).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.upper ht) H.hB))) le_rfl)
  have e := (real_inner_le_norm (H.v t) (H.a t)).trans
    (mul_le_mul_of_nonneg_left a (norm_nonneg _))
  unfold rate
  linarith only [e]

theorem bounded (h : B = 0) (ht : t ∈ Icc 0 T) :
    ‖H.v t‖^2 / 2 + H.P t ≤
      (Real.sqrt (‖H.v 0‖^2 / 2 + H.P 0) + t*(2*A) +
        ∫ s in (0:ℝ)..t, ‖H.b s‖)^2 := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have e (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ H.R 0 s := by
    have z := H.controls 0 (sub hs)
    linarith only [z,sq_nonneg ‖H.v s‖]
  have p (s : ℝ) (_hs : s ∈ Icc 0 t) : 0 ≤ 2*A + ‖H.b s‖ :=
    add_nonneg (mul_nonneg (by norm_num) H.hA) (norm_nonneg _)
  have g (s : ℝ) (hs : s ∈ Icc 0 t) :
      H.rate 0 s ≤ (2*A + ‖H.b s‖)*(2*Real.sqrt (H.R 0 s)) := by
    have j := H.production 0 (sub hs)
    rw [show 2*B+0 = 0 by rw [h]; ring,zero_mul,zero_mul,add_zero,add_comm ‖H.b s‖] at j
    refine j.trans (mul_le_mul_of_nonneg_left ?_ (p _ hs))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (e s hs)]
    linarith only [H.controls 0 (sub hs),sq_nonneg ‖H.v s‖]
  have j := NonLocalLib.Kernel.PIMPower.integrate ht.1 e
    (fun s hs => (H.dR 0 (sub hs)).mono sub) ((H.cRate 0).mono sub)
    (continuousOn_const.add (H.cb.norm.mono sub)) p g
  have i : IntervalIntegrable (fun s => ‖H.b s‖) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact H.cb.norm.mono sub
  have z : H.R 0 0 = ‖H.v 0‖^2 / 2 + H.P 0 := by simp [R,U]
  simp only [Pi.add_apply] at j
  rw [intervalIntegral.integral_add intervalIntegrable_const i,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,← add_assoc,z] at j
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) j 2
  rw [Real.sq_sqrt (e t (right_mem_Icc.mpr ht.1))] at b
  simpa using (H.dominates (q := 0) le_rfl ht).trans b

def exponent (B : ℝ) := 3*(2*B+1)

def load (s : ℝ) := ((2*A)^2 + ‖H.b s‖^2) * Real.exp (-(exponent B*s))

omit [CompleteSpace X] in
theorem cLoad : ContinuousOn H.load (Icc 0 T) :=
  (continuousOn_const.add (H.cb.norm.pow 2)).mul
    (Real.continuous_exp.comp (((continuous_const (y := exponent B)).mul continuous_id).neg)).continuousOn

theorem weighted (ht : t ∈ Icc 0 T) :
    H.R 1 t * Real.exp (-(exponent B*t)) - H.R 1 0 ≤
      ∫ s in (0:ℝ)..t, H.load s := by
  let w := fun s => Real.exp (-(exponent B*s))
  let l := fun s => H.rate 1 s*w s + H.R 1 s*(w s*(-exponent B))
  have dw (s : ℝ) : HasDerivAt w (w s*(-exponent B)) s := by
    simpa [w] using ((hasDerivAt_id' s).const_mul (exponent B)).neg.exp
  have c : ContinuousOn (H.R 1) (Icc 0 T) := fun _ h => (H.dR 1 h).continuousWithinAt
  have d : ContinuousOn w (Icc 0 T) := fun s _ => (dw s).continuousAt.continuousWithinAt
  have h : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have il : IntervalIntegrable l volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (((H.cRate 1).mul d).add (c.mul (d.mul continuousOn_const))).mono h
  have ir : IntervalIntegrable H.load volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact H.cLoad.mono h
  have dl (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun r => H.R 1 r * w r) (l s) s :=
    ((H.dR 1 (h (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).mul (dw s)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((c.mul d).mono h) dl il
  have j : (∫ s in (0:ℝ)..t, l s) ≤ ∫ s in (0:ℝ)..t, H.load s := by
    apply intervalIntegral.integral_mono_on ht.1 il ir
    intro s hs
    have z := H.controls 1 (h hs)
    have b := (H.production 1 (h hs)).trans
      (P20Energy.production (E := H.R 1 s) (mul_nonneg (by norm_num) H.hB)
        (by linarith only [z,sq_nonneg ‖H.v s‖]) (by linarith only [z,sq_nonneg (H.U s)]))
    have a := mul_le_mul_of_nonneg_right b (show 0 ≤ w s from (Real.exp_pos _).le)
    change H.rate 1 s*w s + H.R 1 s*(w s*(-(3*(2*B+1)))) ≤
      ((2*A)^2 + ‖H.b s‖^2) * w s
    linarith only [a]
  rw [e,Pi.mul_apply,Pi.mul_apply,show w 0 = 1 by simp [w],mul_one] at j
  exact j

theorem quadratic (ht : t ∈ Icc 0 T) :
    ‖H.v t‖^2 / 2 + H.P t + ‖H.u t‖^2 / 2 ≤
      Real.exp (exponent B*t) * (‖H.v 0‖^2 / 2 + H.P 0 + ‖H.u 0‖^2 / 2 +
        ∫ s in (0:ℝ)..T, H.load s) := by
  have z : H.R 1 0 = ‖H.v 0‖^2 / 2 + H.P 0 + ‖H.u 0‖^2 / 2 := by
    simp [R,U]
    ring
  have i : IntervalIntegrable H.load volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (ht.1.trans ht.2)]
    exact H.cLoad
  have j := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (.of_forall (fun s => show 0 ≤ H.load s by unfold load; positivity)) i
  have e := (H.weighted ht).trans j
  rw [z] at e
  have r := H.dominates (q := 1) zero_le_one ht
  rw [show (1:ℝ)/2 * ‖H.u t‖^2 = ‖H.u t‖^2/2 by ring] at r
  refine r.trans ?_
  rw [mul_comm (Real.exp _),← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
  exact (sub_le_iff_le_add.mp e).trans_eq (add_comm _ _)

#print axioms bounded
#print axioms quadratic

end NonLocalLib.Application.P20.State.Envelope
end
