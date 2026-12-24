module

public import NonLocalLib.Application.P9Angular
public import NonLocalLib.Application.P9Expansion
public import NonLocalLib.Application.P9Jets
public import NonLocalLib.Kernel.FourthMoments
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P9.Linear.Kernel

open Set MeasureTheory Filter Topology Module
open NonLocalLib.Application.P9.Interior NonLocalLib.Application.P9Expansion
open scoped RealInnerProductSpace

variable {d : ℕ} (K : Kernel d)

/-!
# P9 · The Navier term of the interior expansion

The trace of the Hessian is the vector Laplacian. Contracting the
first output index with a differentiation index gives the gradient
of the divergence. The two possible contractions agree by symmetry.
-/

abbrev Hessian (d : ℕ) := V d →L[ℝ] V d →L[ℝ] V d

def navier (μ : ℝ) (f : V d → V d) (x : V d) : V d :=
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let H := fderiv ℝ (fderiv ℝ f) x
  μ • ((∑ i, H (b i) (b i)) +
    (2:ℝ) • (∑ i, ∑ j, ⟪b i,H (b i) (b j)⟫ • b j))

private theorem evaluate (H : Hessian d) (w z : V d) :
    ⟪H z z,w⟫ =
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    ∑ i, ∑ j, ⟪b i,z⟫ * ⟪b j,z⟫ * ⟪H (b i) (b j),w⟫ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let g (x : V d) := ∑ i, ⟪b i,x⟫ • b i
  have e : g z = z := b.sum_repr' z
  have r : H z z = H (g z) (g z) := by rw [e]
  rw [r]
  unfold g
  rw [map_sum (H _),sum_inner,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h (x : V d) : H (∑ j, ⟪b j,z⟫ • b j) x =
      ∑ j, ⟪b j,z⟫ • H (b j) x := by
    let L := (ContinuousLinearMap.apply ℝ (V d) x).comp H
    change L (∑ j, ⟪b j,z⟫ • b j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  rw [map_smul,h,real_inner_smul_left,sum_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left]
  ring

private theorem split (f : V d → V d) (x w z : V d) :
    ⟪w,term K.modulus (jet 2 f x) z⟫ =
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let H := fderiv ℝ (fderiv ℝ f) x
    (2:ℝ)⁻¹ * ∑ i, ∑ j, K.quartic (b i) (b j) (H (b i) (b j)) w z := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let H := fderiv ℝ (fderiv ℝ f) x
  have h : jet 2 f x z = (2:ℝ)⁻¹ • H z z := by
    rw [jet,iteratedFDeriv_two_apply]
    norm_num [H,Nat.factorial]
  rw [term,real_inner_smul_right,h,real_inner_smul_right,real_inner_comm (H z z) z,evaluate H]
  dsimp only
  simp_rw [quartic,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem contractions (b : OrthonormalBasis (Fin d) ℝ (V d)) (H : Hessian d)
    (sym : ∀ i j, H (b i) (b j) = H (b j) (b i)) (w : V d) :
    (∑ i, ∑ j, (⟪b i,b j⟫ * ⟪H (b i) (b j),w⟫ +
        ⟪b i,H (b i) (b j)⟫ * ⟪b j,w⟫ + ⟪b j,H (b i) (b j)⟫ * ⟪b i,w⟫)) =
      ⟪(∑ i, H (b i) (b i)) +
        (2:ℝ) • (∑ i, ∑ j, ⟪b i,H (b i) (b j)⟫ • b j),w⟫ := by
  have a : (∑ i, ∑ j, ⟪b i,b j⟫ * ⟪H (b i) (b j),w⟫) =
      ∑ i, ⟪H (b i) (b i),w⟫ := by
    have o := orthonormal_iff_ite.mp b.orthonormal
    simp [o,ite_mul]
  have c : (∑ i, ∑ j, ⟪b j,H (b i) (b j)⟫ * ⟪b i,w⟫) =
      ∑ i, ∑ j, ⟪b i,H (b i) (b j)⟫ * ⟪b j,w⟫ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [sym i j]
  simp only [Finset.sum_add_distrib,a,c,inner_add_left,sum_inner,real_inner_smul_left]
  ring

def coefficient (f : V d → V d) (x : V d) (n : ℕ) :=
  ∫ z, term K.modulus (jet n f x) z

theorem navier_eq [NeZero d] {μ : ℝ} (norm : K.τ = 2 * d * (d+2:ℝ) * μ)
    {f : V d → V d} {x : V d} (smooth : ContDiffAt ℝ 2 f x)
    (i : Integrable (term K.modulus (jet 2 f x))) :
    K.coefficient f x 2 = navier μ f x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let H := fderiv ℝ (fderiv ℝ f) x
  have s (i j : Fin d) : H (b i) (b j) = H (b j) (b i) :=
    smooth.isSymmSndFDerivAt (by simp) _ _
  have a : K.prefactor = 2*μ := by
    rw [prefactor,norm]
    have d₀ : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    field_simp
  apply ext_inner_left ℝ
  intro w
  rw [coefficient,← integral_inner i,real_inner_comm (navier μ f x) w]
  let Q (i j : Fin d) := K.quartic (b i) (b j) (H (b i) (b j)) w
  have q (i j : Fin d) : Integrable (Q i j) := K.quartic_int ..
  have e : (fun z => ⟪w,term K.modulus (jet 2 f x) z⟫) =
      fun z => (2:ℝ)⁻¹ * ∑ i, ∑ j, Q i j z := funext (K.split f x w)
  rw [e,integral_const_mul,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => q i j)]
  have r (i : Fin d) : (∫ z, ∑ j, Q i j z) = ∑ j, ∫ z, Q i j z :=
    integral_finsetSum _ (fun j _ => q i j)
  simp_rw [r,Q,K.angular,← Finset.mul_sum,contractions b H s,a]
  change _ = ⟪μ • ((∑ i, H (b i) (b i)) +
    (2:ℝ) • (∑ i, ∑ j, ⟪b i,H (b i) (b j)⟫ • b j)),w⟫
  rw [real_inner_smul_left]
  ring

#print axioms navier_eq



end NonLocalLib.Application.P9.Linear.Kernel
end
