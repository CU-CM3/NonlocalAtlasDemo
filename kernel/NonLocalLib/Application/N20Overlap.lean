module

public import NonLocalLib.Application.N20Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The support matrix need not be a coloring: the indicator of
intersecting supports works, as do finer energy bounds. -/

@[expose] public section
noncomputable section
open Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.XZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m : ℕ} {D : ℝ} {B : Fin m → Block E}

structure Overlap (B : Fin m → Block E) (D : ℝ) where
  w : Fin m → Fin m → ℝ
  pos : ∀ i j, 0 ≤ w i j
  row : ∀ i, ∑ j, w i j ≤ D
  col : ∀ j, ∑ i, w i j ≤ D
  localBound : ∀ i j, ∀ u ∈ (B i).val, ∀ v ∈ (B j).val, ⟪u,v⟫ ≤ w i j * ‖u‖ * ‖v‖

def squares (x : Fin m → E) := ∑ i, ‖x i‖^2

lemma gram (O : Overlap B D) (x y : Fin m → E) (hx : ∀ i, x i ∈ (B i).val)
    (hy : ∀ i, y i ∈ (B i).val) (a : Fin m → Fin m → Prop)
    [DecidableRel a] {t : ℝ} (ht : 0 ≤ t) :
    2*t*(∑ i, ∑ j, if a i j then ⟪x i,y j⟫ else 0) ≤
      D*squares x + D*t^2*squares y := by
  have point (i j : Fin m) :
      2*t*(if a i j then ⟪x i,y j⟫ else 0) ≤
        O.w i j * ‖x i‖^2 + O.w i j * (t^2 * ‖y j‖^2) := by
    have p := O.pos i j
    split
    · have h := mul_le_mul_of_nonneg_left (O.localBound i j _ (hx i) _ (hy j))
        (by positivity : 0 ≤ 2*t)
      linarith only [h,mul_nonneg p (sq_nonneg (‖x i‖ - t*‖y j‖))]
    · rw [mul_zero]
      positivity
  have r : (∑ i, ∑ j, O.w i j * ‖x i‖^2) ≤ D*squares x := by
    rw [squares,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (O.row i) (sq_nonneg _)
  have c : (∑ i, ∑ j, O.w i j * (t^2*‖y j‖^2)) ≤ D*t^2*squares y := by
    rw [Finset.sum_comm,squares,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [← Finset.sum_mul,mul_assoc D]
      exact mul_le_mul_of_nonneg_right (O.col j) (by positivity)
  apply le_trans _ (add_le_add r c)
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => point i j

lemma stableSum (O : Overlap B D) (x : Fin m → E) (hx : ∀ i, x i ∈ (B i).val) :
    ‖∑ i, x i‖^2 ≤ D*squares x := by
  have h := gram O x x hx hx (fun _ _ => True) zero_le_one
  simp only [ite_true] at h
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum]
  linarith

def later (x : Fin m → E) (i : Fin m) := ∑ j, if i < j then x j else 0

def corrections (B : Fin m → Block E) (x : Fin m → E) (r : E) (i : Fin m) :=
  P (B i) (later x i + r)

lemma rowCost (O : Overlap B D) (hD : 1 ≤ D)
    (x : Fin m → E) (hx : ∀ i, x i ∈ (B i).val) (r : E) :
    squares (corrections B x r) ≤ 2*D*‖r‖^2 + 2*D^2*squares x := by
  let z := corrections B x r
  have hz (i : Fin m) : z i ∈ (B i).val := projected _ _
  have point (i : Fin m) :
      ‖z i‖^2 = ⟪z i,r⟫ + ∑ j, if i < j then ⟪z i,x j⟫ else 0 := by
    have h := perp (B i) (later x i+r) (hz i)
    change ⟪later x i + r - z i,z i⟫ = 0 at h
    rw [inner_sub_left,real_inner_self_eq_norm_sq,← real_inner_comm (later x i+r),
      inner_add_right,later,inner_sum] at h
    simp only [apply_ite (inner ℝ (z i)),inner_zero_right] at h
    linarith
  have eq : squares z = ⟪∑ i, z i,r⟫ +
      ∑ i, ∑ j, if i < j then ⟪z i,x j⟫ else 0 := by
    rw [squares,sum_inner,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => point i
  have dp : 0 < D := by linarith
  have h₁ : 4*⟪∑ i, z i,r⟫ ≤ squares z + 4*D*‖r‖^2 := by
    apply le_of_mul_le_mul_left _ dp
    have h := sq_nonneg ‖(∑ i, z i) - (2*D) • r‖
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      real_inner_smul_right] at h
    linarith only [h,stableSum O z hz]
  have h₂ := gram O z x hz hx (fun i j => i < j) (show 0 ≤ 2*D by positivity)
  change squares z ≤ _
  apply le_of_mul_le_mul_left _ dp
  linarith only [h₂,congrArg (D * ·) eq,mul_le_mul_of_nonneg_left h₁ dp.le]

end NonLocalLib.Application.N20.XZ
