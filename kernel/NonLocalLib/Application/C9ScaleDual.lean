module

public import NonLocalLib.Application.C9ScaleDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Skew pairing and its continuity at every conjugate exponent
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


theorem continuous_pair (h : r.HolderConjugate a) (hv : InP a v) :
    Continuous (fun U : LpR n r => ∫ x, U x * v x) := by
  have : Fact (1 ≤ ENNReal.ofReal a) :=
    ⟨ENNReal.one_le_ofReal.mpr (exp_gt h.symm).le⟩
  have := h.ennrealOfReal
  let B := ContinuousLinearMap.mul ℝ ℝ
  let P := ContinuousLinearMap.lpPairing (volume : Measure X)
    (ENNReal.ofReal r) (ENNReal.ofReal a) B
  have he : (fun U : LpR n r => ∫ x, U x * v x) = (fun U => P U (hv.toLp v)) := by
    funext U
    rw [show P U (hv.toLp v) = _ from ContinuousLinearMap.lpPairing_eq_integral B U (hv.toLp v)]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
    rfl
  rw [he]
  exact (P.flip (hv.toLp v)).continuous

variable [NeZero n]

theorem partial_mem (hs : 0 < s) (hl : s < 1) (ha : 1 < a)
    (hd : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (i : Fin n) :
    InP a (partialRiesz s v i) := by
  have : Fact (1 ≤ ENNReal.ofReal a) := ⟨ENNReal.one_le_ofReal.mpr ha.le⟩
  have h := Dp_test hs hl ha (hc.toSchwartzMap hd) hc i
  exact (Lp.memLp _).ae_eq h

theorem skew_test (hs : 0 < s) (hl : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hd' : ContDiff ℝ ∞ v) (hc' : HasCompactSupport v) (i : Fin n) :
    (∫ x, partialRiesz s f i x * v x) = -(∫ x, f x * partialRiesz s v i x) := by
  have hf : MemLp f 2 volume := hd.continuous.memLp_of_hasCompactSupport hc
  have hv : MemLp v 2 volume := hd'.continuous.memLp_of_hasCompactSupport hc'
  have hg := (partial_integrable hs hl hd hc i).2
  have hw := (partial_integrable hs hl hd' hc' i).2
  have he := skew_spectrum
    (test_wave hs hl hd hc i (hf.toLp f) (hg.toLp _) hf.coeFn_toLp hg.coeFn_toLp)
    (test_wave hs hl hd' hc' i (hv.toLp v) (hw.toLp _) hv.coeFn_toLp hw.coeFn_toLp)
  refine Eq.trans ?_ (he.trans ?_)
  · exact integral_congr_ae (hg.coeFn_toLp.mul hv.coeFn_toLp).symm
  exact congrArg Neg.neg (integral_congr_ae (hf.coeFn_toLp.mul hw.coeFn_toLp))

end NonLocalLib.Application.C9.Scale
