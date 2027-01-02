module

public import NonLocalLib.Kernel.DissipativePrimitive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Viscous dissipation with an integrated flux

The spatial norm of a state difference carries the positive viscosity.
The other part of the energy is the squared norm of a flux primitive.
There is no assumption that the state is an admissible spatial test.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.DissipativePrimitive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel.Trajectory

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T τ : ℝ}
    {g : ℝ → G} {u v : ℝ → H}

theorem viscous (hT : 0 ≤ T) (hτ : 0 < τ)
    (hi : IntervalIntegrable g volume 0 T) (ha : AbsolutelyContinuousOnInterval u 0 T)
    (hu : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt u (v t) t) (h₀ : u 0 = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ⟪accum g t,g t⟫ + τ * ⟪u t,v t⟫ ≤ 0) :
    ∀ t ∈ Icc 0 T, u t = 0 ∧ accum g t = 0 := by
  obtain ⟨hp,hg⟩ := velocity_primitive (v := accum g) hT hi
    (fun t _ => by rw [initial,zero_add]; rfl)
  let Y := fun t => ‖accum g t‖^2 + τ * ‖u t‖^2
  have hac : AbsolutelyContinuousOnInterval Y 0 T :=
    (ac_norm_sq hp).add ((ac_norm_sq ha).const_mul τ)
  have hy : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv Y t ≤ 0 := by
    filter_upwards [hd,hg,hu] with t ht he hf
    rw [show deriv Y t = _ from (he.norm_sq.add (hf.norm_sq.const_mul τ)).deriv]
    linarith
  intro t ht
  have hs : AbsolutelyContinuousOnInterval Y 0 t :=
    hac.mono (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  have he : (∫ r in (0:ℝ)..t, deriv Y r) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hy)
  rw [hs.integral_deriv_eq_sub,show Y 0 = 0 by simp [Y,h₀],sub_zero] at he
  unfold Y at he
  constructor
  · apply norm_eq_zero.mp
    by_contra h
    have hpos := mul_pos hτ (sq_pos_of_ne_zero h)
    linarith [sq_nonneg ‖accum g t‖]
  apply norm_eq_zero.mp
  by_contra h
  linarith [sq_pos_of_ne_zero h,mul_nonneg hτ.le (sq_nonneg ‖u t‖)]

end NonLocalLib.Kernel.DissipativePrimitive
