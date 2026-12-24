module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Weighted gradient, divergence and their adjoint identity

Rows inherit Euclidean norms, with the Hilbert sum over the row indices.
Zero weights allow all row vectors to have the same length.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.GraphGradient
open scoped RealInnerProductSpace
open Finset

abbrev Image (I : Type*) := EuclideanSpace ℝ I
abbrev EdgeField (I : Type*) := PiLp 2 (fun _ : I => Image I)

variable {I : Type*} [Fintype I] (a : I → I → ℝ)

def grad : Image I →L[ℝ] EdgeField I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun i => WithLp.toLp 2
        (fun j => (u j - u i) * a i j))
      map_add' := by
        intro u v
        apply PiLp.ext
        intro i
        apply PiLp.ext
        intro j
        simp only [PiLp.add_apply]
        ring
      map_smul' := by
        intro c u
        apply PiLp.ext
        intro i
        apply PiLp.ext
        intro j
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }

def div : EdgeField I →L[ℝ] Image I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (fun i => ∑ j, (p i j - p j i) * a i j)
      map_add' := by
        intro p q
        apply PiLp.ext
        intro i
        simp only [PiLp.add_apply, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        ring
      map_smul' := by
        intro c p
        apply PiLp.ext
        intro i
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
        apply sum_congr rfl
        intro j _
        ring }

theorem grad_apply (u : Image I) (i j : I) : grad a u i j = (u j - u i) * a i j := rfl

theorem div_apply (p : EdgeField I) (i : I) :
    div a p i = ∑ j, (p i j - p j i) * a i j := rfl

/-- Interchange the two ordered endpoints in the incoming part. -/
theorem adjoint (hs : ∀ i j, a j i = a i j) (p : EdgeField I) (u : Image I) :
    ⟪div a p, u⟫ = -⟪p, grad a u⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, div_apply, grad_apply, sum_mul,
    sub_mul, mul_sub, sum_sub_distrib, neg_sub]
  congr 1
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
    ring

end NonLocalLib.Kernel.GraphGradient
