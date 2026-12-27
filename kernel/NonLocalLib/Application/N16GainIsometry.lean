module

public import NonLocalLib.Application.N16GainDomain
public import NonLocalLib.Application.N16
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Scalar Plancherel identity on compactly supported L² functions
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

theorem Basic.square (hu : Basic u) : Integrable (fun x => u x^2) := by
  simpa only [Real.norm_eq_abs,sq_abs] using
    (show Integrable (fun x => ‖u x‖^2) from hu.two.integrable_norm_pow (by norm_num))

theorem Basic.plancherel (hu : Basic u) :
    Integrable (fun ξ => ‖hat u ξ‖^2) ∧ (∫ ξ, ‖hat u ξ‖^2) = ∫ x, u x^2 := by
  let U := hu.two.toLp u
  have he : (U : X → ℝ) =ᵐ[volume] u := hu.two.coeFn_toLp
  have ht : (fun ξ => ‖C9.Dirichlet.trans n U ξ‖^2) =ᵐ[volume] fun ξ => ‖hat u ξ‖^2 := by
    filter_upwards [C9.Dirichlet.integral_trans hu.one U he] with ξ h
    rw [h]
    rfl
  refine ⟨(C9.Dirichlet.integrable_sq _).congr ht,?_⟩
  rw [← integral_congr_ae ht,← C9.Dirichlet.sq_real,C9.Dirichlet.trans_sq,
    C9.Dirichlet.sq_real]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx,Real.norm_eq_abs,sq_abs]

theorem Basic.translated (hu : Basic u) (z : X) :
    Integrable (fun ξ => phase z ξ * ‖hat u ξ‖^2) ∧
    (∫ ξ, phase z ξ * ‖hat u ξ‖^2) = ∫ x, (u (x+z) - u x)^2 := by
  have hi := ((hu.shift z).sub hu).plancherel
  have he : (fun ξ => ‖hat (tr z u - u) ξ‖^2) =
      fun ξ => phase z ξ * ‖hat u ξ‖^2 := by
    ext1 ξ
    rw [hat_sub (hu.shift z) hu,Pi.sub_apply,hat_shift,← sub_one_mul,norm_mul,mul_pow]
    rfl
  rw [he] at hi
  exact hi

theorem Basic.base (hu : Basic u) : H 0 u := by
  refine ⟨hu.continuous.measurable,?_⟩
  unfold mass W
  simpa using hu.plancherel.1

end NonLocalLib.Application.N16.Gain
