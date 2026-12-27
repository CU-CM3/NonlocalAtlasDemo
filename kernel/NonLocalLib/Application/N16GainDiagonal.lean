module

public import NonLocalLib.Application.N16GainJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Gagliardo finiteness and the exact diagonal constant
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

theorem pair_diag (z : ℂ) : pair z z = ‖z‖^2 := by simpa using paired z 1

theorem weighted_iff (hs : 0 ≤ s) (hu : Basic u) :
    H s u ↔ Integrable (fun ξ => P s ξ * ‖hat u ξ‖^2) := by
  constructor
  · intro h
    simpa only [pair_diag] using energy_int hs h h
  intro h
  refine ⟨hu.continuous.measurable,(hu.plancherel.1.add h).mono'
    (mass_meas _ hu.continuous.measurable).aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (mass_nn _ _ _),mass,mul_pow,Pi.add_apply]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right (W_control s x) (sq_nonneg ‖hat u x‖)

variable [NeZero n]

theorem gagliardo_iff (hs : 0 < s) (hl : s < 1) (hu : Basic u) :
    Gagliardo s u ↔ H s u := by
  rw [joint_iff s hu, right_finite (joint_meas _ hu) (joint_nn _ _)
    (fun ξ => (joint_slice hs hl u ξ).1), weighted_iff hs.le hu]
  simp_rw [(joint_slice hs hl u _).2]
  constructor
  · intro he
    have hc := (conversion_pos n hs hl).ne'
    simpa only [inv_mul_cancel_left₀ hc] using he.const_mul (conversion n s)⁻¹
  exact fun h => h.const_mul _

theorem form_diag (hs : 0 < s) (hl : s < 1) (hu : Basic u) (hi : H s u) :
    form s u u = conversion n s * energy s (hat u) (hat u) := by
  rw [joint_eq hu ((gagliardo_iff hs hl hu).mpr hi),energy]
  simp_rw [(joint_slice hs hl u _).2,pair_diag,integral_const_mul]

#print axioms gagliardo_iff
#print axioms form_diag

end NonLocalLib.Application.N16.Gain
