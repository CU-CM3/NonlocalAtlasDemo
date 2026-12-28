module

public import NonLocalLib.Kernel.SpectralCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Constructing the finite min-max spaces from a symmetric operator -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {U : Form H Y} {P : Y → W} {T : W →ₗ[ℝ] W}
variable {m : ℕ}

theorem diagonal_of_basis (hP : Function.Surjective P) (A : W →ₗᵢ[ℝ] H)
    (hA : ∀ y, U.lift y = A (P y))
    (ha : 0 ≤ a) (hp : ∀ x, 0 ≤ ⟪T x,x⟫)
    (hE : ∀ y, U.cost y = ENNReal.ofReal (a * ⟪T (P y),P y⟫))
    (B : OrthonormalBasis (Fin m) ℝ W) (w : Fin m → ℝ)
    (hw : ∀ i, T (B i) = w i • B i) :
    Diagonal U (A ∘ B) (fun i => a * w i) := by
  have step (c : Fin m → ℝ) (y : Y) (hy : P y = ∑ i, c i • B i) :
      U.lift y = ∑ i, c i • (A ∘ B) i ∧
      U.cost y = ENNReal.ofReal (∑ i, a * w i * c i^2) := by
    constructor
    · rw [hA,hy,map_sum]
      simp only [map_smul,Function.comp_apply]
    · rw [hE,hy,map_sum]
      simp only [map_smul,hw,smul_smul]
      rw [B.orthonormal.inner_sum (fun i => c i * w i) c,Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [conj_trivial]
      ring
  refine ⟨B.orthonormal.comp_linearIsometry A,fun i => mul_nonneg ha ?_,fun y => ?_,fun c => ?_⟩
  · have h := hp (B i)
    rw [hw,real_inner_smul_left,real_inner_self_eq_norm_sq,B.orthonormal.norm_eq_one,one_pow,
      mul_one] at h
    exact h
  · exact ⟨_,step _ y (B.sum_repr (P y)).symm⟩
  · obtain ⟨y,hy⟩ := hP (∑ i, c i • B i)
    exact ⟨y,step _ y hy⟩

theorem level_of_symmetric [FiniteDimensional ℝ W] (hm : finrank ℝ W = m)
    (hP : Function.Surjective P)
    (hi : ∀ y z, ⟪U.lift y,U.lift z⟫ = ⟪P y,P z⟫)
    (hT : T.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪T x,x⟫)
    (ha : 0 ≤ a) (hE : ∀ y, U.cost y = ENNReal.ofReal (a * ⟪T (P y),P y⟫)) (i : Fin m) :
    Nonempty (Level U i.val (a * hT.eigenvalues hm i.rev)) := by
  obtain ⟨A,hA⟩ := exists_embedding hP hi
  have D := diagonal_of_basis hP A hA ha hp hE ((hT.eigenvectorBasis hm).reindex Fin.revPerm)
    (fun j => hT.eigenvalues hm j.rev)
    (by intro j; rw [OrthonormalBasis.reindex_apply]; exact hT.apply_eigenvectorBasis hm j.rev)
  exact ⟨orderedLevel D (fun _ _ h => mul_le_mul_of_nonneg_left
    (hT.eigenvalues_antitone hm (Fin.rev_le_rev.mpr h)) ha) i⟩

#print axioms diagonal_of_basis
#print axioms level_of_symmetric
end NonLocalLib.Kernel.VariationalSpectrum
