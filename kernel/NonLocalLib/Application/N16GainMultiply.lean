module

public import NonLocalLib.Application.N16GainCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Fourier image of multiplication for a nonsmooth factor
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

theorem hat_mul (hu : Basic u) (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    hat (g*u) = conv (hat g) (hat u) := by
  obtain ⟨f,hf⟩ := hat_schwartz hd hk
  have hi : Integrable (hat g) := hf.symm ▸ f.integrable
  ext1 ξ
  have he := C9.Dirichlet.exchange hu.complex (hi.comp_sub_left ξ)
  calc
    hat (g*u) ξ = ∫ x, complexify u x * 𝓕 (fun y => hat g (ξ-y)) x := by
      rw [hat,Real.fourier_eq]
      apply integral_congr_ae
      filter_upwards with x
      rw [reflected_hat hd hk,Circle.smul_def,smul_eq_mul]
      simp only [complexify,Pi.mul_apply,Complex.ofReal_mul]
      ring
    _ = ∫ y, hat u y * hat g (ξ-y) := he.symm
    _ = conv (hat g) (hat u) ξ := by
      apply integral_congr_ae
      filter_upwards with y
      exact mul_comm _ _

def H (s : ℝ) (u : X → ℝ) : Prop := Reg s (hat u)

theorem H.mul (hs : 0 < s) (hl : s < 1) (hu : Basic u) (hu' : H s u)
    (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) : H s (g*u) :=
  ((hat_mask hd hk).bound (by linarith : -1 ≤ s) hl.le hu'
    (hu.mul hd.continuous hk).continuous.measurable (hat_mul hu hd hk)).1

theorem H.add (hu : Basic u) (hw : Basic w) (hu' : H s u) (hw' : H s w) : H s (u+w) := by
  rw [H,hat_add hu hw]
  exact Reg.add hu' hw'

#print axioms H.mul

end NonLocalLib.Application.N16.Gain
