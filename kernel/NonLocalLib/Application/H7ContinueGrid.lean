module

public import NonLocalLib.Application.H7ContinueCompact
public import NonLocalLib.Application.H7ContinueSolve
public import NonLocalLib.Application.H7ContinueDuhamel
public import NonLocalLib.Application.H7ContinueSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The L1 grid before spatial discretization

X is the auxiliary solution in L² and Z j is A X at time level
j+1. The elliptic equation S (Z j) = X (j+1) avoids applying an
unbounded differential operator to rough initial data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : H →L[ℝ] H} {x Ax e : H} {X Z : ℕ → H} {α β μ : ℝ}

structure IdealGrid (α β : ℝ) (S : H →L[ℝ] H) (x : H) (X Z : ℕ → H) : Prop where
  inv : Inverse S
  order : 0 < α
  subunit : α < 1
  pos : 0 < β
  initial : X 0 = x
  load : ∀ j, X (j+1) = S (Z j)
  eq : Rows α β X Z

theorem Inverse.grid [CompleteSpace H] (h : Inverse S) (ha : 0 < α) (ha' : α < 1)
    (hb : 0 < β) (x : H) : ∃ X Z, IdealGrid α β S x X Z := by
  have hh (z : H) : β * ‖z‖ ^ 2 ≤ ⟪W α 0 • S z + β • z,z⟫ := by
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left z,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_left (mul_nonneg (pos_W ha ha' 0).le (h.nonnegative _))
  obtain ⟨X,Z,h₀,hZ,he⟩ := grid_exists (L := ContinuousLinearMap.id ℝ H)
    (F := S) (β := β) (α := α) hb hh x
  exact ⟨X,Z,h,ha,ha',hb,h₀,hZ,he⟩

theorem IdealGrid.mode (h : IdealGrid α β S x X Z) (he : Eigen S e μ) (j : ℕ) :
    row α (β * μ) (fun k => ⟪e,X k⟫) j = 0 := by
  have hz := he.2 (Z j)
  rw [← h.load] at hz
  rw [row,mul_assoc,← hz]
  exact h.eq j e

theorem IdealGrid.coordinate (h : IdealGrid α β S x X Z) (he : Eigen S e μ) (j : ℕ) :
    ⟪e,X j⟫ = relax α (β * μ) j * ⟪e,x⟫ := by
  have hp := (mul_pos h.pos he.1).le
  have hh := row_relax (v := fun k => ⟪e,X k⟫) h.order h.subunit hp
    (fun i _ => h.mode he i) (le_refl j)
  rwa [h.initial] at hh

theorem IdealGrid.force (h : IdealGrid α β S x X Z) (he : Eigen S e μ) (j : ℕ) :
    ⟪e,Z j⟫ = μ * relax α (β * μ) (j+1) * ⟪e,x⟫ := by
  rw [he.2 (Z j),← h.load,h.coordinate he,mul_assoc]

theorem IdealGrid.force_difference (h : IdealGrid α β S x X Z) (he : Eigen S e μ) (j : ℕ) :
    ⟪e,Z j-Z (j+1)⟫ = μ * pulse α (β * μ) (j+1+1) * ⟪e,x⟫ := by
  rw [inner_sub_right,h.force he,h.force he,pulse_succ]
  ring

variable [CompleteSpace H]

theorem Inverse.weighted {r C : ℝ} {y : H} (h : Inverse S) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (he : ∀ e μ, Eigen S e μ → r * |⟪e,x⟫| ≤ C * |⟪e,y⟫|) :
    r * ‖x‖ ≤ C * ‖y‖ := by
  rw [← abs_of_nonneg hr,← Real.norm_eq_abs,← norm_smul]
  apply h.transfer hC
  intro e μ hμ
  rw [real_inner_smul_right,abs_mul,abs_of_nonneg hr]
  exact he e μ hμ

theorem IdealGrid.smooth_load (h : IdealGrid α β S x X Z) (hx : S Ax = x) (j : ℕ) :
    ‖Z j‖ ≤ ‖Ax‖ ∧ (↑(j+1:ℕ):ℝ) * ‖Z j-Z (j+1)‖ ≤ 8 * ‖Ax‖ := by
  have hAx (e : H) (μ : ℝ) (he : Eigen S e μ) : ⟪e,Ax⟫ = μ * ⟪e,x⟫ := by
    rw [he.2 Ax,hx]
  constructor
  · rw [← one_mul ‖Ax‖]
    apply h.inv.transfer zero_le_one
    intro e μ he
    have hp := (mul_pos h.pos he.1).le
    rw [h.force he,mul_comm μ,mul_assoc,← hAx _ _ he,abs_mul,
      abs_of_nonneg (relax_nonnegative h.order h.subunit hp _)]
    exact mul_le_mul_of_nonneg_right (relax_le_one h.order h.subunit hp _) (abs_nonneg _)
  · apply h.inv.weighted (by positivity) (by norm_num)
    intro e μ he
    have hp := (mul_pos h.pos he.1).le
    have hn := pulse_nonneg h.order h.subunit hp (j+1+1)
    rw [h.force_difference he,mul_comm μ,mul_assoc,← hAx _ _ he,abs_mul,
      abs_of_nonneg hn,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hl := mul_le_mul_of_nonneg_right (show (↑(j+1:ℕ):ℝ) ≤ ↑(j+1+1:ℕ) by
      exact_mod_cast Nat.le_succ (j+1)) hn
    exact (hl.trans (pulse_bound h.order h.subunit hp (j+1))).trans (by norm_num)

theorem IdealGrid.rough_load (h : IdealGrid α β S x X Z) (j : ℕ) :
    ‖Z j‖ ≤ W α 0 / β * (↑(j+1:ℕ):ℝ)^(-α) * ‖x‖ ∧
    (↑(j+1:ℕ):ℝ) * ‖Z j-Z (j+1)‖ ≤ 8 * (W α 0 / β * (↑(j+1:ℕ):ℝ)^(-α) * ‖x‖) := by
  have hb := h.pos
  have hw := pos_W h.order h.subunit 0
  constructor
  · apply h.inv.transfer (by positivity)
    intro e μ he
    have hp := (mul_pos h.pos he.1).le
    rw [h.force he,abs_mul,abs_of_nonneg (mul_nonneg he.1.le
      (relax_nonnegative h.order h.subunit hp _))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith only [relax_smoothing h.order h.subunit hp (Nat.succ_pos j)]
  · rw [← mul_assoc 8]
    apply h.inv.weighted (by positivity) (by positivity)
    intro e μ he
    have hp := (mul_pos h.pos he.1).le
    have hn := pulse_nonneg h.order h.subunit hp (j+1+1)
    rw [h.force_difference he,abs_mul,abs_of_nonneg (mul_nonneg he.1.le hn),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hb]
    have hl := mul_le_mul_of_nonneg_right (show (↑(j+1:ℕ):ℝ) ≤ ↑(j+1+1:ℕ) by
      exact_mod_cast Nat.le_succ (j+1)) (mul_nonneg hp hn)
    linarith only [hl,pulse_smoothing h.order h.subunit hp (Nat.succ_pos j)]

#print axioms IdealGrid.rough_load
#print axioms IdealGrid.smooth_load

end NonLocalLib.Application.H7Continue
