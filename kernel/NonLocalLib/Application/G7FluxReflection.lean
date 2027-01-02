module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxRadial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Angular averaging without division by the gradient at zero
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Flux

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.PowerFlux
open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7ConsistencyEvent NonLocalLib.Application.G7Radial

open Submodule
open scoped Pointwise RealInnerProductSpace

variable {d : ℕ} {Φ : ℝ → ℝ} {B p : ℝ}

theorem pair_power (hp : 3 ≤ p) (r : ℝ) : psi p r * r = |r|^p := by
  by_cases hr : r = 0
  · simp [hr,psi,Real.zero_rpow (by linarith : p ≠ 0)]
  rw [psi,mul_assoc,← sq,← sq_abs,← Real.rpow_two,
    ← Real.rpow_add (abs_pos.mpr hr),sub_add_cancel]

theorem reflection_sum (hp : 3 ≤ p) (q z : Vec d) (i : Fin d) :
    psi p ⟪q,(ℝ ∙ q).reflection z⟫ * ((ℝ ∙ q).reflection z) i +
      psi p ⟪q,z⟫ * z i = (2*q i/‖q‖^2) * |⟪q,z⟫|^p := by
  let O := (ℝ ∙ q).reflection
  have ho : O q = q := Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self q)
  have he : ⟪q,O z⟫ = ⟪q,z⟫ := by
    calc
      _ = ⟪O q,O z⟫ := by rw [ho]
      _ = _ := O.inner_map_map _ _
  rw [he,Submodule.reflection_singleton_apply,← pair_power hp]
  simp only [two_nsmul,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    RCLike.ofReal_real_eq_id,id_eq]
  ring

theorem averaged_flux (hp : 3 ≤ p) (R : Radial Φ B) (o : Fin d) (q : Vec d) (i : Fin d) :
    ∫ z, psi p ⟪q,z⟫ * z i ∂κ d Φ = constant Φ p o * (‖q‖^(p-2) * q i) := by
  by_cases hq : q = 0
  · simp [hq,psi]
  let O := (ℝ ∙ q).reflection
  let f := fun z : Vec d => psi p ⟪q,z⟫ * z i
  have hf : Continuous f := ((continuous_psi hp).comp (continuous_const.inner continuous_id)).mul
    (by fun_prop)
  have h1 := integrable R hf
  have h2 : Integrable (fun z => f (O z)) (κ d Φ) := integrable R (hf.comp O.continuous)
  have he : (∫ z, f (O z) ∂κ d Φ) + (∫ z, f z ∂κ d Φ) =
      (2*q i/‖q‖^2) * ∫ z, |⟪q,z⟫|^p ∂κ d Φ := by
    rw [← integral_add h2 h1,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => reflection_sum hp q z i)
  rw [invariant R O f,rotated R o] at he
  have hn := norm_pos_iff.mpr hq
  have ht : ‖q‖^p = ‖q‖^(p-2)*‖q‖^2 := by
    rw [← Real.rpow_two,← Real.rpow_add hn,sub_add_cancel]
  rw [ht] at he
  change ∫ z, f z ∂κ d Φ = _
  have hu : (2*q i/‖q‖^2) * (‖q‖^(p-2)*‖q‖^2 * constant Φ p o) =
      2 * (constant Φ p o * (‖q‖^(p-2) * q i)) := by field_simp
  linarith only [hu,he]

end NonLocalLib.Application.G7.Flux
