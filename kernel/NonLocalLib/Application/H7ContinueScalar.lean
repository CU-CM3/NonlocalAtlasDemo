module

public import NonLocalLib.Kernel.CaputoCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Scalar comparison for the homogeneous semidiscrete equation

Jin, Lazarov and Zhou, UCL manuscript (2014), (2.5), p. 5.
We use the difference form of the Caputo derivative multiplied by
Gamma(1−α). In an eigenmode of eigenvalue λ the coefficient q is
λ Gamma(1−α). Rescaling time by τ changes it to q τ^α.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open MeasureTheory Set Real

variable {α q p T R r t x : ℝ} {u v f g : ℝ → ℝ}

def memory (α : ℝ) (u : ℝ → ℝ) (t s : ℝ) := (u t-u s) * (t-s)^(-(α+1))

def marchaud (α : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  t^(-α) * (u t-u 0) + α * ∫ s in (0:ℝ)..t, memory α u t s

structure Equation (α q T : ℝ) (u f : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  finite : ∀ t ∈ Ioc 0 T, IntervalIntegrable (memory α u t) volume 0 t
  eq : ∀ t ∈ Ioc 0 T, marchaud α u t + q * u t = f t

abbrev Mode (α q T : ℝ) (u : ℝ → ℝ) := Equation α q T u (fun _ => 0)

theorem Equation.sub (h : Equation α q T u f) (h' : Equation α p T v g) :
    Equation α q T (fun x => u x-v x) (fun x => f x-g x+(p-q)*v x) := by
  have e (t : ℝ) : memory α (fun x => u x-v x) t =
      fun s => memory α u t s - memory α v t s := by
    funext s
    unfold memory
    ring
  refine ⟨h.cont.sub h'.cont, ?_, ?_⟩
  · intro t ht
    rw [e]
    exact (h.finite t ht).sub (h'.finite t ht)
  · intro t ht
    rw [marchaud, e, intervalIntegral.integral_sub (h.finite t ht) (h'.finite t ht),
      ← h.eq t ht, ← h'.eq t ht, marchaud, marchaud]
    ring

theorem Equation.nonneg (h : Equation α q T u f) (ha : 0 ≤ α) (hq : 0 ≤ q)
    (h₀ : 0 ≤ u 0) (hf : ∀ s ∈ Ioc 0 T, 0 ≤ f s)
    (ht : t ∈ Icc 0 T) : 0 ≤ u t := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩ h.cont
  apply le_trans _ (hmin ht)
  by_contra! hneg
  have hxp : 0 < x := hx.1.lt_of_ne fun e => by rw [← e] at hneg; exact hneg.not_ge h₀
  have hxt : x ∈ Ioc 0 T := ⟨hxp, hx.2⟩
  have hi : 0 ≤ ∫ s in (0:ℝ)..x, -memory α u x s := by
    apply intervalIntegral.integral_nonneg hxp.le
    intro s hs
    apply neg_nonneg.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hmin (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans hx.2⟩)))
      (rpow_nonneg (sub_nonneg.mpr hs.2) _)
  rw [intervalIntegral.integral_neg, neg_nonneg] at hi
  have he := h.eq x hxt
  rw [marchaud] at he
  linarith only [he, hf x hxt, mul_nonpos_of_nonneg_of_nonpos ha hi,
    mul_nonpos_of_nonneg_of_nonpos hq hneg.le,
    mul_neg_of_pos_of_neg (rpow_pos_of_pos hxp (-α)) (sub_neg.mpr (hneg.trans_le h₀))]

theorem Mode.neg (h : Mode α q T u) : Mode α q T (fun x => -u x) := by
  have e (t : ℝ) : memory α (fun x => -u x) t = fun s => -memory α u t s := by
    funext s
    unfold memory
    ring
  refine ⟨h.cont.neg, ?_, ?_⟩
  · intro t ht
    rw [e]
    exact (h.finite t ht).neg
  · intro t ht
    rw [marchaud, e, intervalIntegral.integral_neg]
    have he := h.eq t ht
    rw [marchaud] at he
    linarith only [he]

def dilation (r : ℝ) (u : ℝ → ℝ) (x : ℝ) := u (r*x)

theorem scale_memory (hr : 0 < r) (hx : x ∈ Icc 0 t) :
    memory α (dilation r u) t x = r^(α+1) * memory α u (r*t) (r*x) := by
  have hp := rpow_pos_of_pos hr (α+1)
  rw [memory, memory, dilation, dilation, show r*t-r*x = r*(t-x) by ring,
    mul_rpow hr.le (sub_nonneg.mpr hx.2), rpow_neg hr.le]
  field_simp

theorem Mode.dilate (h : Mode α q T u) (ha : 0 < α) (hr : 0 ≤ r) (hR : r*R ≤ T) :
    Mode α (q * r^α) R (dilation r u) := by
  have hcont : ContinuousOn (dilation r u) (Icc 0 R) :=
    h.cont.comp (continuousOn_const.mul continuousOn_id)
      (fun x hx => ⟨mul_nonneg hr hx.1, (mul_le_mul_of_nonneg_left hx.2 hr).trans hR⟩)
  rcases hr.eq_or_lt with he | hp
  · subst r
    refine ⟨hcont, ?_, ?_⟩
    · intro t ht
      rw [show memory α (dilation 0 u) t = fun _ => 0 by
        funext s
        simp [memory, dilation]]
      exact intervalIntegrable_const
    · intro t ht
      simp [marchaud, memory, dilation, zero_rpow ha.ne']
  have sub (t : ℝ) (ht : t ∈ Ioc 0 R) : r*t ∈ Ioc 0 T :=
    ⟨mul_pos hp ht.1, (mul_le_mul_of_nonneg_left ht.2 hr).trans hR⟩
  refine ⟨hcont, ?_, ?_⟩
  · intro t ht
    have hi := (h.finite _ (sub t ht)).comp_mul_left (c := r)
    rw [zero_div, mul_div_cancel_left₀ _ hp.ne'] at hi
    refine IntervalIntegrable.congr ?_ (hi.const_mul (r^(α+1)))
    intro x hx
    rw [uIoc_of_le ht.1.le] at hx
    exact (scale_memory hp (show x ∈ Icc 0 t from ⟨hx.1.le,hx.2⟩)).symm
  · intro t ht
    have he : (∫ s in (0:ℝ)..t, memory α (dilation r u) t s) =
        ∫ s in (0:ℝ)..t, r^(α+1) * memory α u (r*t) (r*s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1.le]
      exact fun _ hx => scale_memory hp hx
    rw [marchaud, he, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (memory α u (r*t)) hp.ne',
      smul_eq_mul, mul_zero, dilation, dilation, mul_zero, rpow_add_one hp.ne']
    have heq := h.eq _ (sub t ht)
    rw [marchaud, mul_rpow hr ht.1.le, rpow_neg hr] at heq
    have hh := congrArg (r^α * ·) heq
    have hrp := rpow_pos_of_pos hp α
    field_simp at hh ⊢
    linarith only [hh]

end NonLocalLib.Application.H7Continue
