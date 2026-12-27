module

public import NonLocalLib.Application.C9ScaleCommon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extend L² multipliers from the common domain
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


def Controlled.restrict (h : Controlled r T) : common n r →ₗ[ℝ] LpR n r where
  toFun U := packP (T U.val) (h.mem U.property)
  map_add' U V := by
    apply Lp.ext
    refine (pack_ae _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    change (T ((U:Field n)+(V:Field n)) : X → ℝ) =ᵐ[volume] _
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans
      (((pack_ae _ (h.mem U.property)).add (pack_ae _ (h.mem V.property))).symm)
  map_smul' a U := by
    apply Lp.ext
    refine (pack_ae _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    change (T (a • (U:Field n)) : X → ℝ) =ᵐ[volume] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul a (T U.val),pack_ae _ (h.mem U.property)] with x hx hy
    rw [hx,Pi.smul_apply,Pi.smul_apply,hy]
    rfl

def Controlled.extendP (h : Controlled r T) : LpR n r →L[ℝ] LpR n r :=
  h.restrict.extendOfNorm (inclusion n r)

theorem Controlled.on_pack (h : Controlled r T) (hu : InP r U) :
    h.extendP (packP U hu) = packP (T U) (h.mem hu) := by
  have hb : ∃ C, ∀ W, ‖h.restrict W‖ ≤ C * ‖inclusion n r W‖ := by
    obtain ⟨C,hC⟩ := (show ∃ C, Bounded T r C from h)
    refine ⟨C,fun W => ?_⟩
    have hu' : InP r W.val := W.property
    change ‖packP (T W.val) (h.mem hu')‖ ≤ C * ‖packP W.val hu'‖
    rw [pack_norm,pack_norm]
    exact (hC W.val W.property).2
  exact LinearMap.extendOfNorm_eq (inclusion_dense n r) hb (⟨U,hu⟩ : common n r)

def smoothOp (n : ℕ) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hs : 0 < s) :=
  Gop n hs (p:=ENNReal.ofReal r) ENNReal.ofReal_ne_top

theorem smooth_pack (hs : 0 < s) (hr : 1 ≤ r) (hu : InP r U) :
    smoothOp n r hs (packP U hu) =
    packP (J n s U) (bessel_le n hs hr U hu).1 := by
  apply Lp.ext
  have h := Gop_ae hs ENNReal.ofReal_ne_top (packP U hu)
  have k := Gop_ae hs (by norm_num) U
  rw [Gop_eq] at k
  rw [convolve_congr s (pack_ae _ hu)] at h
  exact h.trans (k.symm.trans (pack_ae _ _).symm)

end NonLocalLib.Application.C9.Scale
