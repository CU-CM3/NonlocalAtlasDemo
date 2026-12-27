module

public import NonLocalLib.Application.C9ScaleClosed
public import NonLocalLib.Application.C9ScaleRealAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching the actual fractional derivative on compactly supported tests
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

variable [Fact (1 ≤ ENNReal.ofReal r)]


theorem smoothS (hs : 0 < s) (hr : 1 ≤ r) (φ : 𝓢(X,ℝ)) :
    smoothOp n r hs (φ.toLp (ENNReal.ofReal r)) =
      (realS n s φ).toLp (ENNReal.ofReal r) := by
  rw [← pack_schwartz,smooth_pack hs hr,← pack_schwartz]
  apply Lp.ext
  exact (pack_ae _ _).trans ((EventuallyEq.of_eq (congrArg (fun W : Field n => (W : X → ℝ))
    (realS_J hs φ))).trans (pack_ae _ _).symm)

theorem undo' (s : ℝ) (φ : 𝓢(X,ℝ)) :
    realS n s (realS n (-s) φ) = φ := by simpa using undo (-s) φ

theorem D_test [NeZero n] (hs : 0 < s) (hl : s < 1) (φ : 𝓢(X,ℝ))
    (hc : HasCompactSupport (φ : X → ℝ)) (j : Fin n) :
    (componentD s j ((realS n (-s) φ).toLp 2) : X → ℝ) =ᵐ[volume] partialRiesz s φ j := by
  let ψ := realS n (-s) φ
  have hx : J n s (ψ.toLp 2) = φ.toLp 2 := by rw [realS_J hs]; simp only [ψ,undo']
  have hg : ∀ᵐ ξ, trans n (componentD s j (ψ.toLp 2)) ξ =
      derivSymbol s ξ j * trans n (φ.toLp 2) ξ := by
    have h := gradient hs.le (ψ.toLp 2) j
    rw [hx,D,bundle_get] at h
    exact h
  have hd : ContDiff ℝ ∞ (φ : X → ℝ) := φ.smooth ⊤
  have hi := (partial_integrable hs hl hd hc j).2
  let V : Field n := hi.toLp _
  have h := test_wave hs hl hd hc j (φ.toLp 2) V
    (φ.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume) hi.coeFn_toLp
  have e : componentD s j (ψ.toLp 2) = V := by
    apply trans_inj
    apply Lp.ext
    filter_upwards [hg,h] with ξ a b
    exact a.trans b.symm
  rw [e]
  exact hi.coeFn_toLp

theorem Dp_test [NeZero n] (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (φ : 𝓢(X,ℝ))
    (hc : HasCompactSupport (φ : X → ℝ)) (j : Fin n) :
    ((control_D n hs hl hr j).extendP ((realS n (-s) φ).toLp (ENNReal.ofReal r)) : X → ℝ)
      =ᵐ[volume] partialRiesz s φ j := by
  rw [← pack_schwartz,Controlled.on_pack]
  exact (pack_ae _ _).trans (D_test hs hl φ hc j)

end NonLocalLib.Application.C9.Scale
