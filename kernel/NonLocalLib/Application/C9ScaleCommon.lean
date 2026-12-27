module

public import NonLocalLib.Application.C9ScaleBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The intersection with L² maps densely into Lp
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

abbrev LpR (n : ℕ) (r : ℝ) := Scalar n (ENNReal.ofReal r)

def common (n : ℕ) (r : ℝ) : Submodule ℝ (Field n) where
  carrier := { U | InP r (U : Field n) }
  zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm
  add_mem' := fun h k => sum_mem h k
  smul_mem' := fun a _ h => scale_mem a h

def packP (U : Field n) (h : InP r U) : LpR n r := h.toLp U

theorem pack_ae (U : Field n) (h : InP r U) : (packP U h : X → ℝ) =ᵐ[volume] (U : X → ℝ) :=
  h.coeFn_toLp

theorem pack_norm (U : Field n) (h : InP r U) : ‖packP U h‖ = size r U :=
  Lp.norm_toLp _ _

theorem pack_add (hu : InP r U) (hv : InP r V) :
    packP (U+V) (sum_mem hu hv) = packP U hu + packP V hv := by
  apply Lp.ext
  exact (pack_ae _ _).trans ((Lp.coeFn_add U V).trans
    (((pack_ae U hu).add (pack_ae V hv)).symm.trans (Lp.coeFn_add _ _).symm))

theorem pack_smul (hu : InP r U) (a : ℝ) :
    packP (a • U) (scale_mem a hu) = a • packP U hu := by
  apply Lp.ext
  refine (pack_ae _ _).trans ((Lp.coeFn_smul _ _).trans (EventuallyEq.trans ?_
    (Lp.coeFn_smul _ _).symm))
  filter_upwards [pack_ae U hu] with x hx
  rw [Pi.smul_apply,Pi.smul_apply,hx]

def inclusion (n : ℕ) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] :
    common n r →ₗ[ℝ] LpR n r where
  toFun U := packP U.val U.property
  map_add' U V := pack_add U.property V.property
  map_smul' a U := pack_smul U.property a

theorem schwartz_mem (f : 𝓢(X,ℝ)) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] :
    InP r (f.toLp 2 volume : Field n) :=
  (f.memLp _ (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal r)).ne' volume).ae_eq (f.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume).symm

theorem pack_schwartz [Fact (1 ≤ ENNReal.ofReal r)] (f : 𝓢(X,ℝ)) :
    packP (f.toLp 2) (schwartz_mem f r) = f.toLp (ENNReal.ofReal r) := by
  apply Lp.ext
  have a := f.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume
  have b := f.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal r)).ne' volume
  exact (pack_ae _ (schwartz_mem f r)).trans (a.trans b.symm)

theorem inclusion_dense (n : ℕ) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] :
    DenseRange (inclusion n r) := by
  have h := SchwartzMap.denseRange_toLpCLM (E:=Space n) (F:=ℝ)
    (μ:=volume) (p:=ENNReal.ofReal r) ENNReal.ofReal_ne_top
  intro U
  apply (closure_mono _ (h U))
  rintro _ ⟨f,rfl⟩
  let F : common n r := ⟨f.toLp 2 volume,schwartz_mem f r⟩
  refine ⟨F,?_⟩
  exact pack_schwartz (r:=r) f

end NonLocalLib.Application.C9.Scale
