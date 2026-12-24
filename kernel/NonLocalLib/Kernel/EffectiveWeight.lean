module

public import NonLocalLib.Kernel.SignedEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorb a coercive scalar law into the interaction weight

No parity or differentiability of the scalar law is needed. At a zero
increment the multiplier is one, and neither side divides by zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.EffectiveWeight
open PowerTest SignedTest

structure Law (Φ : ℝ → ℝ) (p L : ℝ) : Prop where
  one : 1 ≤ L
  zero : Φ 0 = 0
  lower : ∀ t, |t|^p ≤ L * (Φ t * t)
  upper : ∀ t, Φ t * t ≤ L * |t|^p

def factor (Φ : ℝ → ℝ) (p t : ℝ) : ℝ := if t = 0 then 1 else Φ t * t / |t|^p

variable {p L : ℝ} {Φ : ℝ → ℝ}

theorem magnitude (hp : 1 < p) (x y : ℝ) :
    flux p x y * (x-y) = |x-y|^p := by
  rcases le_total y x with h|h
  · rw [positive hp h,abs_of_nonneg (sub_nonneg.mpr h),← split_power hp (sub_nonneg.mpr h)]
  rw [← neg_neg (flux p x y),← swap,positive hp h,neg_mul,← mul_neg,neg_sub,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),← split_power hp (sub_nonneg.mpr h)]

theorem constitutive (hp : 1 < p) (a : Law Φ p L) (x y : ℝ) :
    factor Φ p (x-y) * flux p x y = Φ (x-y) := by
  by_cases h : x-y = 0
  · rw [h,a.zero,sub_eq_zero.mp h]
    simp [flux]
  apply mul_right_cancel₀ h
  rw [mul_assoc,magnitude hp,factor,ite_eq_right h]
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (abs_pos.mpr h) p).ne'

theorem range (a : Law Φ p L) (t : ℝ) :
    1 ≤ L * factor Φ p t ∧ factor Φ p t ≤ L := by
  by_cases h : t = 0
  · simpa [factor,h] using a.one
  have hd := Real.rpow_pos_of_pos (abs_pos.mpr h) p
  rw [factor,ite_eq_right h,← mul_div_assoc,le_div_iff₀ hd,one_mul,div_le_iff₀ hd]
  exact ⟨a.lower t,a.upper t⟩

theorem nonnegative (a : Law Φ p L) (t : ℝ) : 0 ≤ factor Φ p t := by
  have hl := lt_of_lt_of_le zero_lt_one a.one
  exact nonneg_of_mul_nonneg_right (zero_le_one.trans (range a t).1) hl

variable {X : Type*} {k w : X → X → ℝ} {u : X → ℝ}

def adjusted (k : X → X → ℝ) (Φ : ℝ → ℝ) (p : ℝ) (u : X → ℝ) (x y : X) :=
  factor Φ p (u x-u y) * k x y

theorem comparable (a : Law Φ p L) (e : Elliptic k w L) (u : X → ℝ) :
    Elliptic (adjusted k Φ p u) w (L*L) where
  pos := mul_self_nonneg _
  kernel x y := mul_nonneg (nonnegative a _) (e.kernel x y)
  lower x y := by
    apply (e.lower x y).trans
    have h := mul_le_mul_of_nonneg_right (range a (u x-u y)).1
      (mul_nonneg e.pos (e.kernel x y))
    rw [one_mul] at h
    exact h.trans_eq (by unfold adjusted; ring)
  upper x y := by
    unfold adjusted
    rw [mul_assoc L L]
    exact (mul_le_mul_of_nonneg_right (range a _).2 (e.kernel x y)).trans
      (mul_le_mul_of_nonneg_left (e.upper x y) e.pos)
  back x y := by
    unfold adjusted
    rw [mul_assoc L L]
    exact (mul_le_mul_of_nonneg_right (range a _).2 (e.kernel y x)).trans
      (mul_le_mul_of_nonneg_left (e.back x y) e.pos)

theorem identity (hp : 1 < p) (a : Law Φ p L) (v : X → ℝ) :
    TestSplit.test (adjusted k Φ p u) (grad p u) v =
      fun z => k z.1 z.2 * Φ (u z.1-u z.2) * (v z.1 - v z.2) := by
  funext z
  simp only [TestSplit.test,adjusted,grad]
  rw [mul_comm (factor _ _ _) _,mul_assoc (k _ _) (factor _ _ _),constitutive hp a]

end NonLocalLib.Kernel.EffectiveWeight
