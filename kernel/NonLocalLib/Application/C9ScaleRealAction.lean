module

public import NonLocalLib.Application.C9ScaleSchwartz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The signed-order operation preserves real Schwartz functions and has a true inverse
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem realS_lift (s : ℝ) (φ : 𝓢(X,ℝ)) :
    embed n ((realS n s φ).toLp 2) = (complexS n s φ).toLp 2 := by
  let f := complexS n s φ
  let W := f.toLp 2 volume
  have hw : cj n W = W := by
    apply (real_iff W).mpr
    have h := complexS_wave s φ
    filter_upwards [h,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h,
      trans_herm (φ.toLp 2)] with ξ hx hy hz
    change wave n (f.toLp 2) ξ = conj (wave n (f.toLp 2) (-ξ))
    unfold f
    rw [hx,hy,map_mul,← hz]
    simp [bessel,mask,freqSq]
  have hf := f.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume
  apply Lp.ext
  filter_upwards [embed_ae ((realS n s φ).toLp 2),
    (realS n s φ).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0),
    hf,cj_ae W] with x hx hy hz hc
  rw [hx,hy]
  change ((f x).re:ℂ) = W x
  rw [hw] at hc
  rw [← hz]
  exact Complex.conj_eq_iff_re.mp hc.symm

theorem realS_wave (s : ℝ) (φ : 𝓢(X,ℝ)) :
    ∀ᵐ ξ, trans n ((realS n s φ).toLp 2) ξ = bessel s ξ * trans n (φ.toLp 2) ξ := by
  change ∀ᵐ ξ, wave n (embed n ((realS n s φ).toLp 2)) ξ = _
  rw [realS_lift]
  exact complexS_wave s φ

theorem undo (s : ℝ) (φ : 𝓢(X,ℝ)) :
    realS n (-s) (realS n s φ) = φ := by
  apply SchwartzMap.injective_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume
  apply trans_inj
  apply Lp.ext
  filter_upwards [realS_wave (-s) (realS n s φ),realS_wave s φ] with ξ hx hy
  have h : 0 < 1+freqSq ξ := by unfold freqSq; positivity
  rw [hx,hy,← mul_assoc,bessel,bessel,← Complex.ofReal_mul,mask,mask,← Real.rpow_add h,
    show -(-s/2) + -(s/2) = 0 by ring,Real.rpow_zero,Complex.ofReal_one,one_mul]

theorem realS_J (hs : 0 < s) (φ : 𝓢(X,ℝ)) :
    J n s (φ.toLp 2) = (realS n s φ).toLp 2 := by
  apply trans_inj
  apply Lp.ext
  filter_upwards [(bessel_symbol hs.le).apply (φ.toLp 2),realS_wave s φ] with ξ hx hy
  exact hx.trans hy.symm

end NonLocalLib.Application.C9.Scale
