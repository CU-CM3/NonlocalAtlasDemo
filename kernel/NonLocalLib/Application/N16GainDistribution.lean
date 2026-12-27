module

public import NonLocalLib.Application.N16GainSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Testing the multiplier against ordinary directional derivatives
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

variable {ℓ : (C9.Space n → ℝ) → ℝ}

open C9.Dirichlet (Field trans)

theorem smooth_basic (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) : Basic φ :=
  ⟨hd.continuous.measurable,hd.continuous.integrable_of_hasCompactSupport hk,
    hd.continuous.memLp_of_hasCompactSupport hk⟩

theorem load_real (hu : Basic u) (hw : Basic w) :
    load (hat u) (hat w) = ∫ x, u x*w x := by
  let U := hu.two.toLp u
  have he : (U : X → ℝ) =ᵐ[volume] u := hu.two.coeFn_toLp
  refine Eq.trans ?_ (Eq.trans (load_l2 U hw) ?_)
  · apply integral_congr_ae
    filter_upwards [C9.Dirichlet.integral_trans hu.one U he] with ξ hx
    rw [hx]
    rfl
  exact integral_congr_ae (he.mul (EventuallyEq.rfl : w =ᵐ[volume] w))

def WeakD (v : X) (u g : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x * g x) = -(∫ x, u x * fderiv ℝ φ x v)

theorem slope_pair (v ξ : X) (z w : ℂ) :
    pair (slope v ξ * z) w = - pair z (slope v ξ * w) := by
  rw [pair_comm,slope_skew,neg_mul]
  simp [pair]

theorem weakD_of_wave (hu : Basic u) {G : Field n}
    (hG : (trans n G : X → ℂ) =ᵐ[volume] gradWave u v) : WeakD v u G := by
  intro φ hd hk
  obtain ⟨hd',hk'⟩ := C10.Inversion.ordinarySmooth hd hk v
  have hh : hat (C10.Inversion.ordinary φ v) = fun ξ => slope v ξ * hat φ ξ :=
    funext (C10.Inversion.ordinarySymbol hd hk v)
  change (∫ x, φ x * G x) = -(∫ x, u x * C10.Inversion.ordinary φ v x)
  simp_rw [mul_comm (φ _) (G _)]
  rw [← load_l2 G (smooth_basic hd hk), ← load_real hu (smooth_basic hd' hk'),
    hh, load, load, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hG] with ξ hx
  rw [hx,gradWave,slope_pair]

theorem WeakD.congr (h : WeakD v u g) (he : g =ᵐ[volume] w) : WeakD v u w := by
  intro φ hd hk
  rw [← h φ hd hk]
  exact integral_congr_ae ((EventuallyEq.rfl : φ =ᵐ[volume] φ).mul he.symm)

#print axioms weakD_of_wave

end NonLocalLib.Application.N16.Gain
