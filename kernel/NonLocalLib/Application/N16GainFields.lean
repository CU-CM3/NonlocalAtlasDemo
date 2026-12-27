module

public import NonLocalLib.Application.N16GainRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Real fields and the ordinary Fourier transform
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

structure Basic (u : X → ℝ) : Prop where
  meas : Measurable u
  one : Integrable u
  two : MemLp u 2 volume

def hat (u : X → ℝ) : X → ℂ := 𝓕 (complexify u)

def tr (v : X) (u : X → ℝ) (x : X) := u (x+v)

namespace Basic

theorem complex (hu : Basic u) : Integrable (complexify u) :=
  hu.one.ofReal (𝕜 := ℂ)

theorem continuous (hu : Basic u) : Continuous (hat u) :=
  VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hu.complex

theorem add (hu : Basic u) (hw : Basic w) : Basic (u+w) :=
  ⟨hu.meas.add hw.meas,hu.one.add hw.one,hu.two.add hw.two⟩

theorem sub (hu : Basic u) (hw : Basic w) : Basic (u-w) :=
  ⟨hu.meas.sub hw.meas,hu.one.sub hw.one,hu.two.sub hw.two⟩

theorem scale (hu : Basic u) (a : ℝ) : Basic (a • u) :=
  ⟨measurable_const.mul hu.meas,hu.one.const_mul a,hu.two.const_mul a⟩

theorem shift (hu : Basic u) (v : X) : Basic (tr v u) :=
  ⟨hu.meas.comp (measurable_id.add measurable_const),hu.one.comp_add_right v,
    hu.two.comp_measurePreserving (measurePreserving_add_right volume v)⟩

theorem mul (hu : Basic u) (hd : Continuous g) (hk : HasCompactSupport g) : Basic (g*u) := by
  obtain ⟨C,hc⟩ := hd.bounded_above_of_compact_support hk
  have hm := hd.measurable.mul hu.meas
  refine ⟨hm, hu.one.bdd_mul hd.aestronglyMeasurable (Eventually.of_forall hc),
    (hu.two.const_mul C).mono hm.aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((hc _).trans (Real.le_norm_self _)) (norm_nonneg _)

end Basic

theorem hat_sub (hu : Basic u) (hw : Basic w) : hat (u-w) = hat u - hat w := by
  have he : complexify (u-w) = complexify u - complexify w := by
    ext1 x
    simp [complexify]
  unfold hat
  rw [he]
  exact funext (wave_sub hu.complex hw.complex)

theorem hat_add (hu : Basic u) (hw : Basic w) : hat (u+w) = hat u + hat w := by
  have h := hat_sub (hu.add hw) hw
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem hat_scale (u : X → ℝ) (a : ℝ) (ξ : X) :
    hat (a • u) ξ = (a:ℂ) * hat u ξ := by
  rw [hat,hat,Real.fourier_eq,Real.fourier_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Circle.smul_def,smul_eq_mul,complexify,Pi.smul_apply,Complex.ofReal_mul]
  ring

theorem hat_shift (u : X → ℝ) (v ξ : X) :
    hat (tr v u) ξ = (fourierChar ⟪v,ξ⟫ : ℂ)*hat u ξ :=
  E6Continue.Spectral.wave_shift (complexify u) v ξ

end NonLocalLib.Application.N16.Gain
