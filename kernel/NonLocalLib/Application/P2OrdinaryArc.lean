module

public import NonLocalLib.Application.P2OrdinaryStates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Quarter circles in the space of bond states
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Ordinary
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

open Real

def arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Y Z : E) (t : ℝ) :=
  cos t • Y + sin t • Z

def tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Y Z : E) (t : ℝ) :=
  (-sin t) • Y + cos t • Z

theorem arc_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y Z : E) (t : ℝ) :
    HasDerivAt (arc Y Z) (tangent Y Z t) t :=
  ((Real.hasDerivAt_cos t).smul_const Y).add ((Real.hasDerivAt_sin t).smul_const Z)

theorem arc_norm {u v : Vec3} (he : ‖u‖ = ‖v‖) (ho : ⟪u,v⟫ = 0)
    (t : ℝ) : ‖arc u v t‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,arc,inner_add_left,inner_add_right,inner_add_right]
  simp only [real_inner_smul_left,real_inner_smul_right]
  have ho2 : ⟪v,u⟫ = 0 := (real_inner_comm u v).trans ho
  simp only [real_inner_self_eq_norm_sq,ho2,ho,he]
  nlinarith only [congrArg (fun a => a * ‖v‖^2) (Real.sin_sq_add_cos_sq t)]

theorem arc_normal {u v : Vec3} (he : ‖u‖ = ‖v‖) (ho : ⟪u,v⟫ = 0)
    (t : ℝ) : ⟪arc u v t, tangent u v t⟫ = 0 := by
  have h := (arc_deriv u v t).norm_sq
  simp only [arc_norm he ho] at h
  linarith only [h.unique (hasDerivAt_const t (‖u‖ ^ 2))]

theorem ae_pair (Y Z : V μ) (a b : ℝ) :
    ⇑(a • Y + b • Z) =ᵐ[μ] fun x => a • Y x + b • Z x := by
  filter_upwards [Lp.coeFn_add (a • Y) (b • Z),Lp.coeFn_smul a Y,Lp.coeFn_smul b Z]
    with x hx hy hz
  rw [hx,Pi.add_apply,hy,hz]
  rfl

/-- Ordinary elasticity (44), (61) at every state without collapsed
bonds. Here τ is the scalar force, which a priori depends on the
entire vector state. -/
def Law (W : V μ → ℝ) (τ : V μ → S μ) :=
  ∀ Y, ∀ h : free Y, HasFDerivAt W
    (innerSL ℝ ((Direction.dir Y h).embed (τ Y))) Y

theorem Law.quarter {W : V μ → ℝ} {τ : V μ → S μ} (law : Law W τ)
    {Y Z : V μ} (h : free Y) (he : ∀ᵐ x ∂μ, ‖Y x‖ = ‖Z x‖)
    (ho : ∀ᵐ x ∂μ, ⟪Y x,Z x⟫ = 0) : W Y = W Z := by
  have hz (t : ℝ) : free (arc Y Z t) := by
    filter_upwards [ae_pair Y Z (cos t) (sin t),he,ho,h] with x hx he ho hy
    rw [arc,hx,← norm_ne_zero_iff,← arc,arc_norm he ho]
    exact norm_ne_zero_iff.mpr hy
  have deriv0 (t : ℝ) : HasDerivAt (W ∘ arc Y Z) 0 t := by
    let d := Direction.dir (arc Y Z t) (hz t)
    have heq : ⟪d.embed (τ (arc Y Z t)),tangent Y Z t⟫ = 0 := by
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [d.embed_ae (τ (arc Y Z t)),ae_pair Y Z (cos t) (sin t),
        ae_pair Y Z (-sin t) (cos t),he,ho] with x hd ha hb he ho
      rw [hd,real_inner_smul_left]
      unfold d Direction.dir
      simp only [real_inner_smul_left]
      have e : ⟪arc Y Z t x, tangent Y Z t x⟫ = 0 := by
        rw [arc,tangent,ha,hb]
        exact arc_normal he ho t
      rw [e,mul_zero,mul_zero]
      rfl
    have hc := (law _ (hz t)).comp_hasDerivAt t (arc_deriv Y Z t)
    rw [innerSL_apply_apply,heq] at hc
    exact hc
  have hc := is_const_of_deriv_eq_zero (fun t => (deriv0 t).differentiableAt)
    (fun t => (deriv0 t).deriv) 0 (π/2)
  simpa [arc] using hc

#print axioms Law.quarter

end NonLocalLib.Application.P2.Ordinary
