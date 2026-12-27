module

public import NonLocalLib.Application.C9RotationLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover strong Lp moments by integrating the two level contributions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

local notation "dt" => (volume.restrict (Ioi (0:ℝ)))
variable {m : ℝ}


def profile (r a : ℝ) (U : Field n) (t : ℝ) (x : X) := layer r a ‖U x‖ t

def massAt (r a : ℝ) (U : Field n) (t : ℝ) := ∫ x, profile r a U t x

theorem profile_meas (r a : ℝ) (U : Field n) :
    Measurable (Function.uncurry (profile r a U)) := by
  have hv := ((Lp.stronglyMeasurable U).measurable.comp (measurable_snd (α:=ℝ))).norm
  unfold Function.uncurry profile layer
  by_cases h : a < r
  · simp only [ite_eq_left h]
    exact Measurable.ite (measurableSet_le measurable_fst hv)
      (measurable_fst.pow_const _ |>.mul (hv.pow_const _)) measurable_const
  simp only [ite_eq_right h]
  exact Measurable.ite (measurableSet_lt hv measurable_fst)
    (measurable_fst.pow_const _ |>.mul (hv.pow_const _)) measurable_const

theorem profile_iff (hr : 0 < r) (ha : 0 ≤ a) (he : a ≠ r) (U : Field n) :
    Integrable (Function.uncurry (profile r a U)) ((dt).prod volume) ↔ InP r U := by
  rw [integrable_prod_iff' (profile_meas _ _ _).aestronglyMeasurable,
    mem_iff hr (Lp.memLp _).aestronglyMeasurable]
  have h (x : X) : (∫ t, ‖Function.uncurry (profile r a U) (t,x)‖ ∂dt) = ‖U x‖^r / |r-a| := by
    refine Eq.trans ?_ (layer_value hr ha he (norm_nonneg _))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact Real.norm_of_nonneg (layer_pos r a (norm_nonneg (U x)) (le_of_lt ht))
  simp_rw [h]
  constructor
  · rintro ⟨_,h⟩
    apply (h.mul_const |r-a|).congr
    filter_upwards with x
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr he.symm))
  exact fun hv => ⟨ae_of_all _ fun x => layer_int hr ha he (norm_nonneg (U x)),hv.div_const _⟩

theorem massAt_int (hr : 0 < r) (ha : 0 ≤ a) (he : a ≠ r) {U : Field n} (hu : InP r U) :
    Integrable (massAt r a U) dt ∧
    (∫ t, massAt r a U t ∂dt) = moment r U / |r-a| := by
  have h := (profile_iff hr ha he U).mpr hu
  refine ⟨h.integral_prod_left,?_⟩
  unfold massAt
  rw [integral_integral_swap h]
  simp only [profile,layer_value hr ha he (norm_nonneg _),moment,integral_div]

end NonLocalLib.Application.C9.Rotation
