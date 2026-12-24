module

public import NonLocalLib.Application.P18
public import NonLocalLib.Kernel.Isotropic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# P18 · Isotropic reduction of the limiting antiplane force

Lipton, Journal of Elasticity 117 (2014), §4.5. For z ≠ 0, the
rescaled profile k(|z|) = f'(0) J(|z|) / (μ |z|) absorbs the two
denominators in the directional projections. Thus μ k(|z|) times
the product of the two unnormalized projections has exactly the
weight in (4.48).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18Wave

open NonLocalLib.Application.P18 NonLocalLib.Kernel.Isotropic MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

variable {k : ℝ → ℝ}

theorem moment (h : Profile Plane k) (u : Plane) :
    (∫ z : Plane, k ‖z‖ * ⟪u,z⟫^2) = ‖u‖^2 := by
  by_cases hu : u = 0
  · simp [hu]
  have hp := norm_pos_iff.mpr hu
  let e := ‖u‖⁻¹ • u
  have hn : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have he : ∀ z : Plane, k ‖z‖ * ⟪u,z⟫^2 = ‖u‖^2 * (k ‖z‖ * ⟪e,z⟫^2) := by
    intro z
    unfold e
    rw [real_inner_smul_left]
    field_simp
  simp_rw [he, integral_const_mul, h.diagonal e hn, mul_one]

theorem product (h : Profile Plane k) (u v : Plane) :
    (∫ z : Plane, k ‖z‖ * (⟪u,z⟫ * ⟪v,z⟫)) = ⟪u,v⟫ := by
  have hi := integral_sub (h.square (u+v)) (h.square (u-v))
  have hid (z : Plane) : k ‖z‖*⟪u+v,z⟫^2 - k ‖z‖*⟪u-v,z⟫^2 =
      4 * (k ‖z‖ * (⟪u,z⟫ * ⟪v,z⟫)) := by
    rw [inner_add_left, inner_sub_left]
    ring
  simp_rw [hid, integral_const_mul, moment h, norm_add_sq_real, norm_sub_sq_real] at hi
  linarith only [hi]

-- claim: P18-t4-4@1
/-- Theorem 4.4, (4.46)–(4.49). Given the stable-bond linearization
error tending to zero and the weak/strong pairing limit before angular
integration, compute the tensor moment and the factor 2μ. The radial
profile is normalized as in (2.8). The crack identification and the
linearization estimate are not derived from the fracture hypotheses. -/
theorem force {D : Set Plane} {μ : ℝ} (h : Profile Plane k)
    (u v : Plane → Plane) (F A : ℕ → ℝ)
    (he : Tendsto (fun n => F n - 2*A n) atTop (𝓝 0))
    (ha : Tendsto A atTop (𝓝 (∫ x in D, μ *
      ∫ z : Plane, k ‖z‖ * (⟪u x,z⟫ * ⟪v x,z⟫)))) :
    Tendsto F atTop (𝓝 (2*μ * ∫ x in D, ⟪u x, v x⟫)) := by
  simp_rw [product h, integral_const_mul] at ha
  simpa only [sub_add_cancel, zero_add, mul_assoc] using he.add (ha.const_mul 2)
#print axioms force

-- claim: P18-t3-4@1
/-- Equations (4.39)–(4.43). For one separated test ψ(t)φ(x), pass
from the horizon balances to the distributional wave balance. R is
the spatial velocity pairing with φ and G the spatial product of
gradients. Use weak convergence against ψ', (4.40) a.e. and (4.41)
as inputs. Density of the tensor tests remains separate. -/
theorem wave {T μ ρ C B : ℝ} (ψ : ℝ → ℝ) (R F : ℕ → ℝ → ℝ) (V G : ℝ → ℝ)
    (hv : Tendsto (fun n => ∫ t in Icc 0 T, deriv ψ t * R n t)
      atTop (𝓝 (∫ t in Icc 0 T, deriv ψ t * V t)))
    (hc : ∀ n, AEStronglyMeasurable (fun t => ψ t * F n t) (volume.restrict (Icc 0 T)))
    (hb : ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖F n t‖ ≤ C)
    (hi : IntegrableOn (fun t => ‖ψ t‖ * C) (Icc 0 T))
    (hf : ∀ᵐ t ∂volume.restrict (Icc 0 T), Tendsto (fun n => F n t) atTop (𝓝 (2*μ*G t)))
    (hm : ∀ n, ρ * (∫ t in Icc 0 T, deriv ψ t * R n t) -
      (∫ t in Icc 0 T, ψ t * F n t) + B = 0) :
    ρ * (∫ t in Icc 0 T, deriv ψ t * V t) -
      2*μ * (∫ t in Icc 0 T, ψ t * G t) + B = 0 := by
  have hl : Tendsto (fun n => ∫ t in Icc 0 T, ψ t * F n t)
      atTop (𝓝 (∫ t in Icc 0 T, ψ t * (2*μ*G t))) := by
    refine tendsto_integral_of_dominated_convergence _ hc hi (fun n => ?_) ?_
    · filter_upwards [hb n] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    · filter_upwards [hf] with t ht
      exact ht.const_mul (ψ t)
  simp_rw [mul_left_comm (ψ _) (2*μ), integral_const_mul] at hl
  apply tendsto_nhds_unique (((hv.const_mul ρ).sub hl).add_const B)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hm n).symm)
#print axioms wave

end NonLocalLib.Application.P18Wave
