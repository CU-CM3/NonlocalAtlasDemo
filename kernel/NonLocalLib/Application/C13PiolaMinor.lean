module

public import NonLocalLib.Application.C13Principal
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Module
open NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Translation
open scoped RealInnerProductSpace NNReal ENNReal ContDiff Real

namespace NonLocalLib.Application.C13.Piola

variable {n k : ℕ} {s : ℝ}
local notation "E" => Space n
local notation "I" => Fin k
local notation "P" => Equiv.Perm (Fin k)


open Equiv Equiv.Perm

def parity (σ : P) : ℝ := ((sign σ : ℤ) : ℝ)

theorem parity_swap (σ : P) {r i : I} (h : i ≠ r) :
    parity (σ * swap i r) = -parity σ := by
  simp [parity,sign_swap h]

/-- Row r, column j of the cofactor matrix, expanded by assigning
distinct columns to the rows. The empty product handles k = 1. -/
theorem expand (M : Matrix I I ℝ) (r j : I) :
    M.adjugate j r = ∑ σ : P, (if σ r = j then parity σ else 0) *
      ∏ i ∈ Finset.univ.erase r, M i (σ i) := by
  rw [Matrix.adjugate_apply,← Matrix.det_transpose,Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),Matrix.updateRow_apply,ite_eq_left rfl,
    Pi.single_apply]
  have h : (∏ i ∈ Finset.univ.erase r, (M.updateRow r (Pi.single j 1)) i (σ i)) =
      ∏ i ∈ Finset.univ.erase r, M i (σ i) := by
    apply Finset.prod_congr rfl
    exact fun i hi => by rw [Matrix.updateRow_apply,ite_eq_right (Finset.mem_erase.mp hi).1]
  rw [h]
  split <;> simp_all [parity]

theorem applied_sum {α : Type*} (S : Finset α) (g : α → E →L[ℝ] ℝ) (v : E) :
    (∑ i ∈ S, g i) v = ∑ i ∈ S, g i v := by
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ v) g S

theorem applied_scale (a : ℝ) (T : E →L[ℝ] ℝ) (v : E) :
    (a • T) v = a • T v := rfl

variable (A : Fin k → Fin k → Space n → ℝ)

def cof (r j : I) (x : E) := (Matrix.of fun i l => A i l x).adjugate j r

theorem dif_cof (h : ∀ i j, Differentiable ℝ (A i j)) (r j : I) (x v : E) :
    fderiv ℝ (cof A r j) x v =
      ∑ σ : P, (if σ r = j then parity σ else 0) *
        ∑ i ∈ Finset.univ.erase r, (∏ m ∈ (Finset.univ.erase r).erase i, A m (σ m) x) *
          fderiv ℝ (A i (σ i)) x v := by
  have hd (σ : P) : DifferentiableAt ℝ
      (fun z => ∏ i ∈ Finset.univ.erase r, A i (σ i) z) x :=
    (HasFDerivAt.finsetProd (g:=fun i => A i (σ i)) (u:=Finset.univ.erase r)
      (fun i _ => (h i (σ i) x).hasFDerivAt)).differentiableAt
  unfold cof
  simp only [expand,Matrix.of_apply]
  rw [fderiv_fun_sum (fun σ _ => (hd σ).const_mul _),applied_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [fderiv_const_mul (hd σ),fderiv_finsetProd (g:=fun i => A i (σ i))
    (fun i _ => h i (σ i) x),applied_scale,applied_sum]
  simp only [applied_scale,smul_eq_mul]

/-- Classical Piola cancellation in arbitrary distinct directions.
Each differentiated factor is paired with the permutation that
exchanges its column with the cofactor's free column. -/
theorem cancellation (v : I → E) (h : ∀ i j, Differentiable ℝ (A i j))
    (mixed : ∀ i j l x, fderiv ℝ (A i j) x (v l) = fderiv ℝ (A i l) x (v j))
    (r : I) (x : E) : ∑ j, fderiv ℝ (cof A r j) x (v j) = 0 := by
  let R := Finset.univ.erase r
  let term := fun i (σ : P) => parity σ * ((∏ m ∈ R.erase i, A m (σ m) x) *
    fderiv ℝ (A i (σ i)) x (v (σ r)))
  have zero (i : I) (hi : i ∈ R) : ∑ σ, term i σ = 0 := by
    have ne := (Finset.mem_erase.mp hi).1
    apply Finset.sum_involution (fun σ _ => σ * swap i r)
    · intro σ _
      have he : (∏ m ∈ R.erase i, A m ((σ * swap i r) m) x) =
          ∏ m ∈ R.erase i, A m (σ m) x := by
        apply Finset.prod_congr rfl
        intro m hm
        obtain ⟨a,b⟩ := Finset.mem_erase.mp hm
        rw [Perm.mul_apply,swap_apply_of_ne_of_ne a (Finset.mem_erase.mp b).1]
      unfold term
      rw [parity_swap σ ne,he,Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_right,
        mixed i (σ i) (σ r)]
      ring
    · intro σ _ _ he
      have h' := congrArg (fun p : P => p i) he
      simp only [Perm.mul_apply,swap_apply_left] at h'
      exact ne (σ.injective h'.symm)
    · exact fun _ _ => Finset.mem_univ _
    · exact fun σ _ => by simp [mul_assoc]
  simp_rw [dif_cof A h]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ : P, ∑ i ∈ R, term i σ := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      simp only [Finset.mul_sum,term,R]
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_eq_zero zero

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smooth coefficients with the two uniform estimates used for
integrability near zero and at infinity. -/
structure Good (f : E → X) : Prop where
  smooth : ContDiff ℝ 1 f
  bound : ∃ B : ℝ≥0, ∀ x, ‖f x‖ ≤ B
  lip : ∃ L, LipschitzWith L f

theorem good_const (a : X) : Good (fun _ : E => a) :=
  ⟨contDiff_const,⟨‖a‖₊,fun _ => le_rfl⟩,0,lipschitzWith_iff_norm_sub_le.mpr (by simp)⟩

theorem Good.add {f g : E → X} (a : Good f) (b : Good g) :
    Good (fun x => f x + g x) := by
  obtain ⟨A,u⟩ := a.bound
  obtain ⟨B,v⟩ := b.bound
  obtain ⟨L,l⟩ := a.lip
  obtain ⟨M,m⟩ := b.lip
  exact ⟨a.smooth.add b.smooth,⟨A+B,fun x => (norm_add_le _ _).trans
    (add_le_add (u x) (v x))⟩,L+M,l.add m⟩

theorem Good.mul {f g : E → ℝ} (a : Good f) (b : Good g) :
    Good (fun x => f x * g x) := by
  obtain ⟨A,u⟩ := a.bound
  obtain ⟨B,v⟩ := b.bound
  obtain ⟨L,l⟩ := a.lip
  obtain ⟨M,m⟩ := b.lip
  refine ⟨a.smooth.mul b.smooth,⟨A*B,fun x => ?_⟩,L*B+A*M,?_⟩
  · rw [norm_mul]; exact mul_le_mul (u x) (v x) (norm_nonneg _) A.coe_nonneg
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [show f x * g x - f y * g y = (f x - f y)*g x + f y*(g x - g y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (l.norm_sub_le x y) (v x) (norm_nonneg _) (by positivity))
    (mul_le_mul (u y) (m.norm_sub_le x y) (norm_nonneg _) (by positivity))).trans_eq (by
      push_cast
      ring)

theorem Good.scale {f : E → ℝ} (a : Good f) (w : X) :
    Good (fun x => f x • w) := by
  obtain ⟨A,u⟩ := a.bound
  obtain ⟨L,l⟩ := a.lip
  refine ⟨a.smooth.smul_const w,⟨A*‖w‖₊,fun x => ?_⟩,L*‖w‖₊,?_⟩
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (u x) (norm_nonneg _)
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [← sub_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_right (l.norm_sub_le x y) (norm_nonneg w)).trans_eq (by
    push_cast
    ring)

theorem good_sum {α : Type*} (S : Finset α) {f : α → E → X} (h : ∀ i, Good (f i)) :
    Good (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (good_const (n:=n) (0:X))
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem good_prod {α : Type*} (S : Finset α) {f : α → E → ℝ} (h : ∀ i, Good (f i)) :
    Good (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (good_const (n:=n) (1:ℝ))
  | @insert i S hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem good_cof {A : I → I → E → ℝ} (h : ∀ i j, Good (A i j)) (r j : I) :
    Good (cof A r j) := by
  unfold cof
  simp only [expand,Matrix.of_apply]
  exact good_sum _ (fun σ => (good_const _).mul (good_prod _ (fun i => h i (σ i))))

end NonLocalLib.Application.C13.Piola
