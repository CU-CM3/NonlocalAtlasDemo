module

public import NonLocalLib.Application.F5ContinueGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic barrier and its normalized gradient

The Hessian T acts on the whole Euclidean space. The divergence of
the unit normal is the trace of T on the tangent hyperplane at x.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {E Ω : Set (Space n)} {x y e : Space n}
  {T : Space n →L[ℝ] Space n} {b : OrthonormalBasis (Fin n) ℝ (Space n)}
local notation "X" => Space n

def Sym (T : X →L[ℝ] X) := ∀ y z, ⟪T y,z⟫ = ⟪y,T z⟫

def test (x e : X) (T : X →L[ℝ] X) (y : X) :=
  ⟪e,y-x⟫ + (1/2:ℝ) * ⟪T (y-x),y-x⟫

def grad (x e : X) (T : X →L[ℝ] X) (y : X) := e + T (y-x)

def normal (x e : X) (T : X →L[ℝ] X) (y : X) :=
  ‖grad x e T y‖⁻¹ • grad x e T y

def tr (b : OrthonormalBasis (Fin n) ℝ X) (T : X →L[ℝ] X) := ∑ i, ⟪b i,T (b i)⟫

def tangential (b : OrthonormalBasis (Fin n) ℝ X) (e : X) (T : X →L[ℝ] X) :=
  tr b T - ⟪e,T e⟫

theorem test_smooth (x e : X) (T : X →L[ℝ] X) :
    ContDiff ℝ 1 (test x e T) := by
  have h : ContDiff ℝ 1 (fun z => z-x) := contDiff_id.sub contDiff_const
  exact (contDiff_const.inner ℝ h).add
    (contDiff_const.mul ((T.contDiff.comp h).inner ℝ h))

theorem grad_smooth (x e : X) (T : X →L[ℝ] X) :
    ContDiff ℝ 1 (grad x e T) := by unfold grad; fun_prop

theorem normal_smooth (h : grad x e T y ≠ 0) : ContDiffAt ℝ 1 (normal x e T) y := by
  have hd := (grad_smooth x e T).contDiffAt (x:=y)
  exact ((hd.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul hd

theorem normal_unit (h : grad x e T y ≠ 0) : ‖normal x e T y‖ = 1 := by
  rw [normal,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem grad_deriv (x e y : X) (T : X →L[ℝ] X) : fderiv ℝ (grad x e T) y = T := by
  have h : HasFDerivAt (fun v => v-x) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const x
  exact (HasFDerivAt.const_add e (T.hasFDerivAt.comp y h)).fderiv

theorem test_deriv (hT : Sym T) (x e y v : X) :
    fderiv ℝ (test x e T) y v = ⟪grad x e T y,v⟫ := by
  let f := fun z : X => z-x
  have h : HasFDerivAt f (ContinuousLinearMap.id ℝ X) y := (hasFDerivAt_id y).sub_const x
  have h' : HasFDerivAt (T ∘ f) T y := T.hasFDerivAt.comp y h
  have h₁ := (hasFDerivAt_const (𝕜:=ℝ) e y).inner ℝ h
  have h₂ := h'.inner ℝ h
  have h₃ := h₁.fun_add (h₂.fun_const_smul (1/2:ℝ))
  change fderiv ℝ (fun z => ⟪e,f z⟫ + (1/2:ℝ) • ⟪(T ∘ f) z,f z⟫) y v = _
  rw [h₃.fderiv]
  change ⟪e,v⟫ + ⟪(0:X),f y⟫ + (1/2:ℝ) * (⟪T (f y),v⟫ + ⟪T v,f y⟫) = _
  rw [inner_zero_left,grad,inner_add_left,real_inner_comm (f y) (T v),← hT]
  unfold f
  ring

theorem steep (hT : Sym T) (x e y v : X) (hv : ‖v‖ ≤ 1) :
    0 ≤ fderiv ℝ (test x e T) y (normal x e T y - v) := by
  rw [test_deriv hT,inner_sub_right,sub_nonneg,normal,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  refine (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ?_)
  rcases eq_or_ne (grad x e T y) 0 with h|h
  · simp [h]
  have hh := norm_pos_iff.mpr h
  rw [le_inv_mul_iff₀ hh,pow_two]

theorem unit_deriv {N : X → X} (h : DifferentiableAt ℝ N x)
    (hu : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1) (v : X) : ⟪N x,fderiv ℝ N x v⟫ = 0 := by
  have heq : (fun y => ⟪N y,N y⟫) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [hu] with y hy
    rw [real_inner_self_eq_norm_sq,hy,one_pow]
  have hh := fderiv_inner_apply ℝ h h v
  rw [heq.fderiv_eq,fderiv_const_apply,real_inner_comm
    (N x) (fderiv ℝ N x v)] at hh
  change (0:ℝ) = _ at hh
  linarith

theorem grad_near (hu : ‖e‖ = 1) (x : X) (T : X →L[ℝ] X) :
    ∀ᶠ y in 𝓝 x, grad x e T y ≠ 0 :=
  (grad_smooth x e T).continuous.continuousAt.eventually_ne (by
    simpa [grad] using (norm_ne_zero_iff.mp (show ‖e‖≠0 by linarith)))

theorem curvature (b : OrthonormalBasis (Fin n) ℝ X) (x : X) (hu : ‖e‖ = 1) (T : X →L[ℝ] X) :
    div b (normal x e T) x = tangential b e T := by
  let N := normal x e T
  let f := fun y => ‖grad x e T y‖⁻¹
  have h := grad_near hu x T
  have hh : grad x e T x ≠ 0 := h.self_of_nhds
  have hg := (grad_smooth x e T).contDiffAt (x:=x)
  have hf : DifferentiableAt ℝ f x :=
    ((hg.norm ℝ hh).inv (norm_ne_zero_iff.mpr hh)).differentiableAt one_ne_zero
  have hN : DifferentiableAt ℝ N x := (normal_smooth hh).differentiableAt one_ne_zero
  have hg' := hg.differentiableAt one_ne_zero
  have hh' := unit_deriv hN (h.mono fun _ hy => normal_unit hy) e
  have hfx : f x = 1 := by simp [f,grad,hu]
  have hgx : grad x e T x = e := by simp [grad]
  have hnx : N x = e := by simp [N,normal,grad,hu]
  rw [hnx,show N = f • grad x e T from rfl,fderiv_smul hf hg',hfx,hgx,grad_deriv] at hh'
  change ⟪e,(1:ℝ) • (T e) + (fderiv ℝ f x e) • e⟫ = 0 at hh'
  rw [one_smul,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at hh'
  change div b (f • grad x e T) x = _
  rw [div_smul b hf hg',hfx,one_mul,hgx]
  unfold div tangential tr
  rw [grad_deriv]
  linarith

#print axioms curvature

end NonLocalLib.Application.F5.ClassicalArea
