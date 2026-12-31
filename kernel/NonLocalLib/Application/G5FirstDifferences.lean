module

public import NonLocalLib.Application.G5SamplingLimit
public import NonLocalLib.Application.G6CloudBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, first differences of integrable representatives

The ordered absolute difference is integrable on each translated overlap. These estimates use only L¹ norms.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)

/-- An actual measurable, globally L¹ representative. -/
structure SummableField (u : E → ℝ) : Prop where
  measurable : Measurable u
  finite : Integrable u vol

def total (u : E → ℝ) := ∫ x, |u x|

def shift (S : Set E) (u : E → ℝ) (z : E) := ∫ x, |increment S u z x|

def scatter (S : Set E) (u : E → ℝ) (R : ℝ) :=
  ∫ z : E, if ‖z‖ ≤ R then shift S u z else 0

def oscillation (S : Set E) (u : E → ℝ) (R : ℝ) (x : E) :=
  ∫ z : E, if ‖z‖ ≤ R then |increment S u z x| else 0

theorem shift_nonneg (S : Set E) (u : E → ℝ) (z : E) : 0 ≤ shift S u z :=
  integral_nonneg fun _ => abs_nonneg _

theorem oscillation_nonneg (S : Set E) (u : E → ℝ) (R : ℝ) (x : E) :
    0 ≤ oscillation S u R x := by
  apply integral_nonneg
  intro z
  change 0 ≤ if ‖z‖ ≤ R then |increment S u z x| else 0
  split <;> positivity

theorem SummableField.sub_const (hu : SummableField u) (hf : volume A ≠ ⊤) (c : ℝ) :
    IntegrableOn (fun y => |u y - c|) A :=
  (hu.finite.integrableOn.sub (integrableOn_const hf)).abs

theorem SummableField.meas (hu : SummableField u) (s : MeasurableSet S) :
    Measurable (Function.uncurry (increment S u)) := by
  have add : Measurable (fun z : E × E => z.2 + z.1) := measurable_snd.add measurable_fst
  exact Measurable.ite ((measurable_snd s).inter (add s))
    ((hu.measurable.comp add).sub (hu.measurable.comp measurable_snd)) measurable_const

theorem SummableField.meas_shift (hu : SummableField u) (s : MeasurableSet S) :
    Measurable (shift S u) :=
  (StronglyMeasurable.integral_prod_right (hu.meas s).norm.stronglyMeasurable).measurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_bound (S : Set E) (u : E → ℝ) (z x : E) :
    |increment S u z x| ≤ |u (x+z)| + |u x| := by
  unfold increment
  split
  · exact abs_sub _ _
  · rw [abs_zero];positivity

theorem SummableField.integrable (hu : SummableField u) (s : MeasurableSet S) (z : E) :
    Integrable (fun x => |increment S u z x|) := by
  have m := (hu.meas s).comp (measurable_const (a := z) |>.prodMk measurable_id)
  exact ((hu.finite.abs.comp_add_right z).add hu.finite.abs).mono'
    m.norm.aestronglyMeasurable (Eventually.of_forall fun x => by
      change ‖|increment S u z x|‖ ≤ _
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_bound _ _ _ _)

theorem shift_bound (hu : SummableField u) (s : MeasurableSet S) (z : E) :
    shift S u z ≤ 2 * total u := by
  have right : Integrable (fun x => |u (x + z)|) := hu.finite.abs.comp_add_right z
  have h := integral_mono (hu.integrable s z) (right.add hu.finite.abs) (abs_bound S u z)
  change shift S u z ≤ ∫ x, |u (x + z)| + |u x| at h
  rw [integral_add right hu.finite.abs,integral_add_right_eq_self (fun x => |u x|) z] at h
  unfold total
  linarith only [h]

theorem truncated_shift (hu : SummableField u) (s : MeasurableSet S) (R : ℝ) :
    Integrable (fun z : E => if ‖z‖ ≤ R then shift S u z else 0) := by
  have finite := (isCompact_closedBall (0 : E) R).measure_lt_top (μ := volume)
  have hi : IntegrableOn (shift S u) (closedBall 0 R) := by
    apply (integrableOn_const (C := 2 * total u) finite.ne).mono'
      (hu.meas_shift s).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (shift_nonneg _ _ _)]
    exact shift_bound hu s z
  have eq : (fun z : E => if ‖z‖ ≤ R then shift S u z else 0) =
      (closedBall 0 R).indicator (shift S u) := by
    funext z
    simp only [indicator, mem_closedBall, dist_zero_right]
  rw [eq]
  exact hi.integrable_indicator measurableSet_closedBall

theorem pairs (hu : SummableField u) (s : MeasurableSet S) (R : ℝ) :
    Integrable (Function.uncurry (fun z x : E =>
      if ‖z‖ ≤ R then |increment S u z x| else 0)) (volume.prod volume) := by
  have meas : Measurable (Function.uncurry (fun z x : E =>
      if ‖z‖ ≤ R then |increment S u z x| else 0)) :=
    Measurable.ite (measurableSet_le measurable_fst.norm measurable_const)
      ((hu.meas s).norm) measurable_const
  apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with z
    by_cases hz : ‖z‖ ≤ R
    · simpa only [Function.uncurry, hz, ↓reduceIte] using hu.integrable s z
    · simp only [Function.uncurry, hz, ↓reduceIte]
      exact integrable_zero _ _ _
  · apply (truncated_shift hu s R).congr
    filter_upwards with z
    by_cases hz : ‖z‖ ≤ R
    · simp only [Function.uncurry, hz, ↓reduceIte, Real.norm_eq_abs, abs_abs, shift]
    · simp [Function.uncurry, hz]

theorem oscillation_integrable (hu : SummableField u) (s : MeasurableSet S) (R : ℝ) :
    Integrable (oscillation S u R) := (pairs hu s R).integral_prod_right

theorem scatter_eq (hu : SummableField u) (s : MeasurableSet S) (R : ℝ) :
    scatter S u R = ∫ x, oscillation S u R x := by
  unfold oscillation
  rw [← integral_integral_swap (pairs hu s R)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : ‖z‖ ≤ R <;> simp [hz, shift]

/-- Row-integral version of the absolute oscillation. The change y = x+z uses
translation invariance, including at a boundary point. -/
theorem row_integral (S : Set E) (u : E → ℝ) (R : ℝ) (x : E) :
    oscillation S u R x =
      ∫ y in closedBall x R, if x ∈ S ∧ y ∈ S then |u y - u x| else 0 := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with z
  simp only [indicator, mem_closedBall, dist_eq_norm, add_sub_cancel_left, increment]
  split_ifs <;> simp

/-- Any measurable cell inside the observation ball contributes at most
the local oscillation. -/
theorem cell (hu : SummableField u) (s : MeasurableSet S) (t : MeasurableSet A)
    {x : E} (hx : x ∈ S) (sub : A ⊆ S) (near : A ⊆ closedBall x R) :
    (∫ y in A, |u y - u x|) ≤ oscillation S u R x := by
  rw [row_integral]
  have same : (∫ y in A, |u y - u x|) =
      ∫ y in A, if x ∈ S ∧ y ∈ S then |u y - u x| else 0 := by
    apply setIntegral_congr_fun t
    intro y hy
    simp [hx, sub hy]
  rw [same]
  have integr : IntegrableOn (fun y => if x ∈ S ∧ y ∈ S then |u y - u x| else 0)
      (closedBall x R) := by
    have base := hu.sub_const (isCompact_closedBall x R).measure_lt_top.ne (u x)
    have eq : (fun y => if x ∈ S ∧ y ∈ S then |u y - u x| else 0) =
        S.indicator (fun y => |u y - u x|) := by
      funext y
      simp [indicator, hx]
    rw [eq]
    exact base.integrable.indicator s
  apply setIntegral_mono_set integr _ near.eventuallySubset
  filter_upwards with y
  change 0 ≤ if x ∈ S ∧ y ∈ S then |u y - u x| else 0
  split <;> positivity

#print axioms shift_nonneg
#print axioms oscillation_nonneg
#print axioms SummableField.sub_const
#print axioms SummableField.meas
#print axioms SummableField.meas_shift
#print axioms abs_bound
#print axioms SummableField.integrable
#print axioms shift_bound
#print axioms truncated_shift
#print axioms pairs
#print axioms oscillation_integrable
#print axioms scatter_eq
#print axioms row_integral
#print axioms cell

end NonLocalLib.Application.G5.Variation
