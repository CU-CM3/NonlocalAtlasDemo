module

public import NonLocalLib.Application.I6GradedRoute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaled value-gradient basis on a simplex or tensor cell

The two components of each shape vector are the nodal function and h times its physical gradient. Only affine reproduction, local cardinality and a scaled shape bound are used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]


abbrev Pair (d : ℕ) := ℝ × Plane d

structure Shape (K : Chart d h) (C : ℝ) {σ : Type*} (v : σ → Plane d) where
  nodes : Finset σ
  size : (nodes.card:ℝ) ≤ C
  phi : σ → Plane d → Pair d
  smooth : ∀ j, Continuous (phi j)
  bound : ∀ j ∈ nodes, ∀ x ∈ K.R.cell, ‖phi j x‖ ≤ C
  exactAffine : ∀ (r : ℝ) (g : Plane d) (x : Plane d), x ∈ K.R.cell →
    (∑ j ∈ nodes, (r + ⟪g,v j⟫) • phi j x) = (r + ⟪g,K.loc x⟫, h • g)

namespace Shape
variable {K : Chart d h} {σ : Type*} {v : σ → Plane d} (S : Shape K C v)

def assemble (a : σ → ℝ) (x : Plane d) := ∑ j ∈ S.nodes, a j • S.phi j x

def mismatch (a : σ → ℝ) (f : Field d) (x : Plane d) :=
  S.assemble a x - (K.u f x,h • K.grad f x)

theorem mismatch_cont (a : σ → ℝ) (f : Field d) : Continuous (S.mismatch a f) := by
  have hc : Continuous (S.assemble a) :=
    continuous_finsetSum _ fun j _ => (continuous_const (y:=a j)).smul (S.smooth j)
  exact hc.sub ((K.cont_u f).prodMk ((continuous_const (y:=h)).smul (K.cont_g f)))

theorem square_sum (w : σ → Pair d) (P : Finset σ) :
    ‖∑ j ∈ P, w j‖^2 ≤ (P.card:ℝ) * ∑ j ∈ P, ‖w j‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) (fun j => ‖w j‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by simpa using h)

theorem shape_bound {a b : σ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ j ∈ S.nodes, (a j - b j)^2 ≤ T)
    {x : Plane d} (hx : x ∈ K.R.cell) :
    ‖S.assemble a x - S.assemble b x‖^2 ≤ C^4 * T := by
  unfold assemble
  rw [← Finset.sum_sub_distrib]
  apply (square_sum _ _).trans
  have h : ∀ j ∈ S.nodes, ‖a j • S.phi j x - b j • S.phi j x‖^2 ≤ T*C^2 := by
    intro j hj
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul (hd j hj) (pow_le_pow_left₀ (norm_nonneg _) (S.bound j hj x hx) 2)
      (sq_nonneg _) hT
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hc := S.size
  have hn : 0 ≤ C := (Nat.cast_nonneg _).trans hc
  apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  exact le_trans (le_of_eq (by ring : (S.nodes.card:ℝ) * ((S.nodes.card:ℝ) * (T*C^2)) =
    (S.nodes.card:ℝ)^2 * (T*C^2))) ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring))

end Shape

end Reference

end NonLocalLib.Application.I6.Graded
