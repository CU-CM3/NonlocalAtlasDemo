module

public import NonLocalLib.Application.N16GainMarginal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Fractional differences in physical and Fourier variables
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

variable {u w f φ ψ : C9.Space n → ℝ}
open E6Continue.Spectral

variable {K S T : Set (C9.Space n)}

open C7Weighted

def joint (s : ℝ) (u : X → ℝ) (p : X × X) :=
  radial s p.1 * (phase p.1 p.2 * ‖hat u p.2‖^2)

theorem joint_meas (s : ℝ) (hu : Basic u) : Measurable (joint s u) := by
  exact (show Measurable (fun p : X × X => radial s p.1) by unfold radial; fun_prop).mul
    (phase_cont.measurable.mul ((hu.continuous.measurable.comp measurable_snd).norm.pow_const 2))

theorem joint_nn (s : ℝ) (u : X → ℝ) (p : X × X) : 0 ≤ joint s u p :=
  mul_nonneg (radial_nonneg _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem shift_nn (s : ℝ) (u : X → ℝ) (p : X × X) : 0 ≤ shiftSlab s u p :=
  mul_nonneg (radial_nonneg _ _) (sq_nonneg _)

theorem shifted_joint (s : ℝ) (hu : Basic u) (z : X) :
    (∫ x, shiftSlab s u (x,z)) = ∫ ξ, joint s u (z,ξ) := by
  simp only [shiftSlab,joint,integral_const_mul,(hu.translated z).2]

theorem joint_iff (s : ℝ) (hu : Basic u) :
    Gagliardo s u ↔ Integrable (joint s u) μ₂ := by
  have hm : Measurable (shiftSlab s u) := by
    have hh := hu.meas
    unfold shiftSlab radial
    fun_prop
  have hi (z : X) : Integrable (fun x => shiftSlab s u (x,z)) :=
    ((hu.shift z).sub hu).square.const_mul (radial s z)
  have hi' (z : X) : Integrable (fun ξ => joint s u (z,ξ)) := (hu.translated z).1.const_mul (radial s z)
  rw [shift_finite s hu,right_finite hm (shift_nn _ _) hi,
    left_finite (joint_meas _ hu) (joint_nn _ _) hi']
  simp_rw [shifted_joint s hu]

theorem joint_eq (hu : Basic u) (hi : Gagliardo s u) :
    form s u u = ∫ ξ, ∫ z, joint s u (z,ξ) := by
  have hi' := (joint_iff _ hu).mp hi
  rw [shift_integral s hu,integral_prod_symm _ ((shift_finite s hu).mp hi),
    ← integral_prod_symm _ hi',integral_prod _ hi']
  simp_rw [shifted_joint s hu]

variable [NeZero n]

def conversion (n : ℕ) [NeZero n] (s : ℝ) :=
  (2*π)^(2*s) / coefficient (C9.Space n) (2*s)

theorem conversion_pos (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1) :
    0 < conversion n s :=
  div_pos (by positivity) (coefficient_pos ⟨by linarith,by linarith⟩)

theorem joint_slice (hs : 0 < s) (hl : s < 1) (u : X → ℝ) (ξ : X) :
    Integrable (fun z => joint s u (z,ξ)) ∧
    (∫ z, joint s u (z,ξ)) = conversion n s * (P s ξ * ‖hat u ξ‖^2) := by
  simp only [joint,← mul_assoc]
  refine ⟨(C7.Interior.uncut_symbol hs hl ξ).mul_const _,?_⟩
  rw [integral_mul_const]
  congr 1
  have h := C7.Interior.calibrated_radial hs hl ξ
  have hc : 0 < coefficient X (2*s) := coefficient_pos ⟨by linarith,by linarith⟩
  rw [conversion,P,div_mul_eq_mul_div,eq_div_iff hc.ne',mul_comm _ (coefficient X _),h]
  exact Real.mul_rpow (by positivity) (norm_nonneg _)

end NonLocalLib.Application.N16.Gain
