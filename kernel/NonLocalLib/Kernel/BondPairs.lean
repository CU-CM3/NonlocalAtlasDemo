module

public import NonLocalLib.Kernel.BondScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair integration at a fixed radius

Changing the order of integration turns the displacement estimate into
a bound on the oscillation over every nearby cell. Both the global
Poincaré inequality and the finite-cover compactness argument use this.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Metric Set Filter
open scoped Classical

namespace NonLocalLib.Kernel.BondScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S A : Set E} {u v : E → ℝ} {R : ℝ}

/-- The unnormalized local variance about the point value. -/
def oscillation (S : Set E) (u : E → ℝ) (R : ℝ) (x : E) :=
  ∫ z : E, if ‖z‖ ≤ R then increment S u z x ^ 2 else 0

theorem oscillation_nonneg (S : Set E) (u : E → ℝ) (R : ℝ) (x : E) :
    0 ≤ oscillation S u R x := by
  apply integral_nonneg
  intro z
  change 0 ≤ if ‖z‖ ≤ R then increment S u z x ^ 2 else 0
  split <;> positivity

theorem Square.on_finite (hu : Square u) (finite : volume A ≠ ⊤) :
    IntegrableOn u A := by
  have one : IntegrableOn (fun _ : E => (1 : ℝ)) A := integrableOn_const finite
  apply (one.add hu.finite.integrableOn).mono' hu.measurable.aestronglyMeasurable
  filter_upwards with x
  change ‖u x‖ ≤ 1 + u x ^ 2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (u x + 1 / 2)],
    by linarith only [sq_nonneg (u x - 1 / 2)]⟩

theorem Square.sub (hu : Square u) (hv : Square v) : Square (fun x => u x - v x) := by
  refine ⟨hu.measurable.sub hv.measurable, ?_⟩
  apply ((hu.finite.add hv.finite).const_mul 2).mono'
    (((hu.measurable.sub hv.measurable).pow_const (2 : ℕ)).aestronglyMeasurable)
  filter_upwards with x
  change ‖(u x - v x) ^ 2‖ ≤ 2 * (u x ^ 2 + v x ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (u x + v x)]

theorem Square.sub_const (hu : Square u) (finite : volume A ≠ ⊤) (c : ℝ) :
    IntegrableOn (fun y => (u y - c) ^ 2) A := by
  have sq : IntegrableOn (fun y => u y ^ 2) A := hu.finite.integrableOn
  have cons : IntegrableOn (fun _ : E => c ^ 2) A := integrableOn_const finite
  have eq : (fun y => (u y - c) ^ 2) = fun y => u y ^ 2 - 2 * c * u y + c ^ 2 :=
    funext fun _ => by ring
  rw [eq]
  exact (sq.sub ((hu.on_finite finite).const_mul _)).add cons

private theorem truncated_shift (hu : Square u) (s : MeasurableSet S) (R : ℝ) :
    Integrable (fun z : E => if ‖z‖ ≤ R then shift S u z else 0) := by
  have finite := (isCompact_closedBall (0 : E) R).measure_lt_top (μ := volume)
  have hi : IntegrableOn (shift S u) (closedBall 0 R) := by
    apply (integrableOn_const (C := 4 * mass u) finite.ne).mono'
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

private theorem pairs (hu : Square u) (s : MeasurableSet S) (R : ℝ) :
    Integrable (Function.uncurry (fun z x : E =>
      if ‖z‖ ≤ R then increment S u z x ^ 2 else 0)) (volume.prod volume) := by
  have meas : Measurable (Function.uncurry (fun z x : E =>
      if ‖z‖ ≤ R then increment S u z x ^ 2 else 0)) :=
    Measurable.ite (measurableSet_le measurable_fst.norm measurable_const)
      ((hu.meas s).pow_const (2 : ℕ)) measurable_const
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
    · simp only [Function.uncurry, hz, ↓reduceIte, Real.norm_eq_abs, abs_pow, sq_abs, shift]
    · simp [Function.uncurry, hz]

theorem oscillation_integrable (hu : Square u) (s : MeasurableSet S) (R : ℝ) :
    Integrable (oscillation S u R) := (pairs hu s R).integral_prod_right

theorem scatter_eq (hu : Square u) (s : MeasurableSet S) (R : ℝ) :
    scatter S u R = ∫ x, oscillation S u R x := by
  unfold oscillation
  rw [← integral_integral_swap (pairs hu s R)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : ‖z‖ ≤ R <;> simp [hz, shift]

/-- Row-integral version of the variance. The change y = x+z uses
translation invariance, including at a boundary point. -/
theorem variance (S : Set E) (u : E → ℝ) (R : ℝ) (x : E) :
    oscillation S u R x =
      ∫ y in closedBall x R, if x ∈ S ∧ y ∈ S then (u y - u x) ^ 2 else 0 := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with z
  simp only [indicator, mem_closedBall, dist_eq_norm, add_sub_cancel_left, increment]
  split_ifs <;> simp

/-- Any measurable cell inside the observation ball contributes at most
the local variance. -/
theorem cell (hu : Square u) (s : MeasurableSet S) (t : MeasurableSet A)
    {x : E} (hx : x ∈ S) (sub : A ⊆ S) (near : A ⊆ closedBall x R) :
    (∫ y in A, (u y - u x) ^ 2) ≤ oscillation S u R x := by
  rw [variance]
  have same : (∫ y in A, (u y - u x) ^ 2) =
      ∫ y in A, if x ∈ S ∧ y ∈ S then (u y - u x) ^ 2 else 0 := by
    apply setIntegral_congr_fun t
    intro y hy
    simp [hx, sub hy]
  rw [same]
  have integr : IntegrableOn (fun y => if x ∈ S ∧ y ∈ S then (u y - u x) ^ 2 else 0)
      (closedBall x R) := by
    have base := hu.sub_const (isCompact_closedBall x R).measure_lt_top.ne (u x)
    have eq : (fun y => if x ∈ S ∧ y ∈ S then (u y - u x) ^ 2 else 0) =
        S.indicator (fun y => (u y - u x) ^ 2) := by
      funext y
      simp [indicator, hx]
    rw [eq]
    exact base.integrable.indicator s
  apply setIntegral_mono_set integr _ near.eventuallySubset
  filter_upwards with y
  change 0 ≤ if x ∈ S ∧ y ∈ S then (u y - u x) ^ 2 else 0
  split <;> positivity

/-- A lower bound on a large observation ball gives the uniform
Poincaré inequality after subdivision. -/
theorem poincare {k : ℝ → ℝ} {a c δ L : ℝ} (core : Core k a c)
    (hδ : 0 < δ) (size : a * δ ≤ R) (hu : Square u)
    (s : MeasurableSet S) (hs : Convex ℝ S) (finite : FiniteEnergy S u k δ)
    (pos : 0 < L) (lower : ∀ x, L * u x ^ 2 ≤ oscillation S u R x) :
    mass u ≤ ((2 * R / a) ^ (finrank ℝ E + 2) / c / L) * energy S u k δ := by
  have long := integral_mono (hu.finite.const_mul L)
    (oscillation_integrable hu s R) lower
  rw [integral_const_mul, ← scatter_eq hu s] at long
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_comm]
  exact long.trans (compare core hδ size hu s hs finite)

end NonLocalLib.Kernel.BondScale
