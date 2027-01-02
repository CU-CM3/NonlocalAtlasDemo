module

public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The scalar subdifferential of absolute value

The characterization by contact with a supporting line yields both
maximal monotonicity and the complete set of possible selections.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.AbsoluteGraph

open Set
open scoped Classical

open Function

def Supports (r a : ℝ) : Prop := ∀ z : ℝ, |r| + a * (z - r) ≤ |z|

theorem contact {r a : ℝ} :
    Supports r a ↔ |a| ≤ 1 ∧ a * r = |r| := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h (-1)
    have h₃ := h (2*r)
    rw [abs_mul] at h₃
    norm_num at h₀ h₁ h₂ h₃
    have he : a * r = |r| := by nlinarith
    exact ⟨abs_le.mpr ⟨by nlinarith,by nlinarith⟩,he⟩
  · rintro ⟨ha,hr⟩ z
    rw [mul_sub,hr]
    have hb : a*z ≤ |z| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ha
    linarith

theorem zero {a : ℝ} : Supports 0 a ↔ |a| ≤ 1 := by simp [contact]

theorem above {r a : ℝ} (hr : 0 < r) : Supports r a ↔ a = 1 := by
  rw [contact,abs_of_pos hr]
  exact ⟨fun h => mul_right_cancel₀ hr.ne' (h.2.trans (one_mul r).symm),
    fun e => by simp [e]⟩

theorem below {r a : ℝ} (hr : r < 0) : Supports r a ↔ a = -1 := by
  rw [contact,abs_of_neg hr]
  exact ⟨fun h => mul_right_cancel₀ hr.ne (h.2.trans (neg_one_mul r).symm),
    fun e => by simp [e]⟩

theorem mono {r s a b : ℝ} (ha : Supports r a) (hb : Supports s b) :
    0 ≤ (a-b) * (r-s) := by
  nlinarith [ha s,hb r]

theorem maximal {r a : ℝ} (h : ∀ s b, Supports s b → 0 ≤ (a-b) * (r-s)) :
    Supports r a := by
  have h₁ := h (|r|+1) 1 ((above (by positivity : 0 < |r|+1)).mpr rfl)
  have h₂ := h (-|r|-1) (-1) ((below (by linarith [abs_nonneg r] : -|r|-1 < 0)).mpr rfl)
  have hu : a ≤ 1 := by
    by_contra! ha
    exact (not_lt_of_ge h₁) (mul_neg_of_pos_of_neg (sub_pos.mpr ha)
      (by linarith [le_abs_self r]))
  have hl : -1 ≤ a := by
    by_contra! ha
    exact (not_lt_of_ge h₂) (mul_neg_of_neg_of_pos (sub_neg.mpr ha)
      (by linarith [neg_le_abs r]))
  rcases lt_trichotomy r 0 with hr|hr|hr
  · rw [below hr]
    have e := h 0 (-1) (zero.mpr (by norm_num))
    nlinarith
  · exact hr.symm ▸ zero.mpr (abs_le.mpr ⟨hl,hu⟩)
  · rw [above hr]
    have e := h 0 1 (zero.mpr (by norm_num))
    nlinarith

theorem full_domain : {r : ℝ | ∃ a, Supports r a} = univ := by
  apply eq_univ_of_forall
  intro r
  rcases lt_trichotomy r 0 with h|h|h
  · exact ⟨-1,(below h).mpr rfl⟩
  · subst r
    exact ⟨0,zero.mpr (by norm_num)⟩
  exact ⟨1,(above h).mpr rfl⟩

theorem potential : ConvexOn ℝ univ (fun x : ℝ => |x|) ∧
    Continuous (fun x : ℝ => |x|) ∧ (∀ x : ℝ, 0 ≤ |x|) ∧ Supports 0 0 := by
  refine ⟨?_,continuous_id.abs,abs_nonneg,zero.mpr (by norm_num)⟩
  rw [show (fun x : ℝ => |x|) = norm from funext fun _ => (Real.norm_eq_abs _).symm]
  exact convexOn_norm convex_univ

end NonLocalLib.Kernel.AbsoluteGraph
