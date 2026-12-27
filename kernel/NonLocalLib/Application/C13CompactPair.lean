module

public import NonLocalLib.Application.C13CompactTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing a weakly null input with a bounded part of the kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

open C10.Average
variable {D S : Set (Space n)} {ν : Measure (Space n)} {B : ℝ}
  {w : ℕ → LpR n p}

theorem pair_null (hw : WeakLimit w 0) (h : p.HolderConjugate a) (hf : InP a f) :
    Tendsto (fun i => ∫ y, w i y * f y) atTop (𝓝 0) := by
  have : Fact (1 ≤ ENNReal.ofReal a) :=
    ⟨ENNReal.one_le_ofReal.mpr (exp_gt h.symm).le⟩
  have := h.ennrealOfReal
  let L := ContinuousLinearMap.mul ℝ ℝ
  let T := ContinuousLinearMap.lpPairing (volume : Measure X)
    (ENNReal.ofReal p) (ENNReal.ofReal a) L
  have ht := hw (T.flip (hf.toLp f))
  rw [map_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  change T (w i) (hf.toLp f) = _
  rw [show T (w i) (hf.toLp f) = _ from ContinuousLinearMap.lpPairing_eq_integral L _ _]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]
  rfl

theorem part_pair (hs : 0 < s) (hD : MeasurableSet D) (f : X → ℝ) (x : X) :
    part (lawG n s) D f x = ∫ y, f y * D.indicator (g s) (x-y) := by
  rw [part,← integral_indicator hD,lawG,integral_withDensity_eq_integral_toReal_smul
    (g_meas n s).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_sub_left_eq_self (μ:=volume) (fun z => f z * D.indicator (g s) (x-z)) x]
  apply integral_congr_ae
  filter_upwards with z
  rw [sub_sub_cancel,ENNReal.toReal_ofReal (g_pos hs z),smul_eq_mul]
  by_cases hz : z ∈ D <;> simp [hz,mul_comm]

theorem shifted_mem (hf : InP a f) (x : X) :
    InP a (fun y => f (x-y)) ∧ size a (fun y => f (x-y)) = size a f := by
  have h := Measure.measurePreserving_sub_left (volume : Measure X) x
  exact ⟨hf.comp_measurePreserving h,congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable h)⟩

end NonLocalLib.Application.C13.Compact
