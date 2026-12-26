module

public import NonLocalLib.Application.F5StationaryLocal
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, the cofactor identity for a shear

Changing each coordinate along a compactly supported scalar function
suffices. Symmetry of the second derivative cancels both potential
second-order terms in the divergence.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def shear (f : X → ℝ) (e x : X) := x + f x • e

def cofactor (f : X → ℝ) (e x v : X) :=
  (1 + fderiv ℝ f x e) • v - fderiv ℝ f x v • e

def transport (f : X → ℝ) (e : X) (V : X → X) (x : X) :=
  cofactor f e x (V (shear f e x))

theorem shear_smooth (hf : ContDiff ℝ 2 f) (e : X) : ContDiff ℝ 1 (shear f e) :=
  contDiff_id.add ((hf.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).smul contDiff_const)

theorem shear_fderiv (hf : DifferentiableAt ℝ f x) (e : X) :
    fderiv ℝ (shear f e) x = ContinuousLinearMap.id ℝ X + (fderiv ℝ f x).smulRight e :=
  ((hasFDerivAt_id x).add (hf.hasFDerivAt.smul_const e)).fderiv

theorem shear_det (hf : DifferentiableAt ℝ f x) (e : X) :
    (fderiv ℝ (shear f e) x).det = 1 + fderiv ℝ f x e := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let c := Module.Basis.singleton Unit ℝ
  let g := (fderiv ℝ f x).toLinearMap
  let u := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e
  have he : g.comp u = g e • LinearMap.id := by
    apply LinearMap.ext
    intro t
    change g (t • e) = g e * t
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [shear_fderiv hf]
  change LinearMap.det (LinearMap.id + u.comp g) = 1 + g e
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,LinearMap.toMatrix_comp _ c,
    Matrix.det_one_add_mul_comm,← LinearMap.toMatrix_comp,he]
  simp [Matrix.det_unique]

theorem clm_add_action (A B : X →L[ℝ] X) (v : X) : (A+B) v = A v + B v := rfl

theorem div_comp_shear (b : OrthonormalBasis (Fin n) ℝ X) (hf : ContDiff ℝ 2 f)
    (hV : ContDiff ℝ 1 V) (e x : X) :
    div b (V ∘ shear f e) x = div b V (shear f e x) +
      fderiv ℝ f x (fderiv ℝ V (shear f e x) e) := by
  have hd := hf.differentiable (by norm_num) x
  have hφ := (shear_smooth hf e).differentiable one_ne_zero x
  have hm := hV.differentiable one_ne_zero (shear f e x)
  unfold div
  simp only [fderiv_comp x hm hφ,shear_fderiv hd,ContinuousLinearMap.comp_apply,
    clm_add_action,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    map_add,map_smul,inner_add_right,real_inner_smul_right,Finset.sum_add_distrib]
  congr 1
  have hh := congrArg (fderiv ℝ f x) (b.sum_repr (fderiv ℝ V (shear f e x) e))
  simpa only [map_sum,map_smul,smul_eq_mul,b.repr_apply_apply,mul_comm] using hh

theorem transport_smooth (hf : ContDiff ℝ 2 f) (he : ContDiff ℝ 1 V) (e : X) :
    ContDiff ℝ 1 (transport f e V) := by
  have hg : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hv := he.comp (shear_smooth hf e)
  exact ((contDiff_const.add (hg.clm_apply contDiff_const)).smul hv).sub
    ((hg.clm_apply hv).smul contDiff_const)

theorem div_cofactor (b : OrthonormalBasis (Fin n) ℝ X) (hf : ContDiff ℝ 2 f)
    (hV : ContDiff ℝ 1 V) (x e : X) :
    div b (fun y => cofactor f e y (V y)) x =
      (1+fderiv ℝ f x e)*div b V x - fderiv ℝ f x (fderiv ℝ V x e) := by
  let g := fderiv ℝ f
  let m y := g y e
  let q y := g y (V y)
  have hg : DifferentiableAt ℝ g x :=
    (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiable one_ne_zero _
  have hm : DifferentiableAt ℝ m x := hg.clm_apply (differentiableAt_const _)
  have hv := hV.differentiable one_ne_zero x
  have hq : DifferentiableAt ℝ q x := hg.clm_apply hv
  have he : (fun y => cofactor f e y (V y)) =
      ((fun y => 1 + m y) • V) - (q • (fun _ => e)) := rfl
  have hme : fderiv ℝ (fun y => 1 + m y) x (V x) = fderiv ℝ g x (V x) e := by
    rw [fderiv_const_add]
    unfold m
    rw [fderiv_clm_apply hg (differentiableAt_const _)]
    simp
  have hqe : fderiv ℝ q x e = g x (fderiv ℝ V x e) + fderiv ℝ g x (V x) e := by
    unfold q
    rw [fderiv_clm_apply hg hv]
    change _ + fderiv ℝ g x e (V x) = _
    exact congrArg (fun a => g x (fderiv ℝ V x e) + a)
      (hf.contDiffAt.isSymmSndFDerivAt (by simp) e (V x))
  rw [he,div_diff b ((hm.const_add 1).smul hv) (hq.smul (differentiableAt_const _)),
    div_smul b (hm.const_add _) hv,div_smul b hq (differentiableAt_const _),hme,hqe,
    show div b (fun _ => e) x = 0 by simp [div]]
  change (1 + g x e) * _ + _ - _ = (1 + g x e)*_ - g x _
  ring

theorem div_transport (b : OrthonormalBasis (Fin n) ℝ X) (hf : ContDiff ℝ 2 f)
    (hV : ContDiff ℝ 1 V) (x e : X) :
    div b (transport f e V) x = (1+fderiv ℝ f x e) * div b V (shear f e x) := by
  have hd := hf.differentiable (by norm_num) x
  have hφ := (shear_smooth hf e).differentiable one_ne_zero x
  have hm := hV.differentiable one_ne_zero (shear f e x)
  change div b (fun y => cofactor f e y ((V ∘ shear f e) y)) x = _
  rw [div_cofactor b hf (hV.comp (shear_smooth hf e)),
    div_comp_shear b hf hV,fderiv_comp x hm hφ,shear_fderiv hd]
  simp only [ContinuousLinearMap.comp_apply,clm_add_action,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul,smul_eq_mul]
  ring

#print axioms div_transport

end NonLocalLib.Application.F5.ClassicalArea
