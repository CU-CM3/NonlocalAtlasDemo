module

public import NonLocalLib.Kernel.BondCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior difference quotients from nonlocal energies

To control a displacement h e, average over an intermediate displacement
z in the ball of radius h. The two legs then have length at most 2h.
The interior mask is one on every fixed compact test support for small h.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Metric Set Filter
open scoped Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.BondScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} {u : E → ℝ} {h : ℝ} {e : E}

/-- Points at least 2h away from every excluded point, including the
whole-space case in which the intersection is empty-indexed. -/
def deep (S : Set E) (h : ℝ) := ⋂ y : (Sᶜ : Set E), {x | 2 * h ≤ dist y.val x}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem interior {x : E} (hx : x ∈ deep S h) {z : E} (close : ‖z‖ < 2 * h) : x + z ∈ S := by
  by_contra out
  have far : 2 * h ≤ dist (x + z) x := (mem_iInter.mp hx ⟨x + z, out⟩)
  rw [dist_eq_norm, add_sub_cancel_left] at far
  exact close.not_ge far

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem deep_meas (S : Set E) (h : ℝ) : MeasurableSet (deep S h) :=
  (isClosed_iInter fun _y : (Sᶜ : Set E) =>
    isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet

def jump (S : Set E) (u : E → ℝ) (h : ℝ) (e : E) :=
  (deep S h).indicator (fun x => u (x + h • e) - u x)

def quotient (S : Set E) (u : E → ℝ) (h : ℝ) (e : E) (x : E) :=
  jump S u h e x / h

theorem Square.jump (hu : Square u) (S : Set E) (h : ℝ) (e : E) :
    Square (jump S u h e) := by
  have shifted : Square (fun x => u (x + h • e)) :=
    ⟨hu.measurable.comp (measurable_id.add_const _), hu.finite.comp_add_right _⟩
  have diff := shifted.sub hu
  refine ⟨diff.measurable.indicator (deep_meas S h), ?_⟩
  apply (diff.finite.indicator (deep_meas S h)).congr
  filter_upwards with x
  by_cases hx : x ∈ deep S h <;> simp [BondScale.jump, hx]

theorem Square.quotient (hu : Square u) (S : Set E) (h : ℝ) (e : E) :
    Square (quotient S u h e) := by
  refine ⟨(hu.jump S h e).measurable.div_const _, ?_⟩
  simp only [BondScale.quotient, div_pow]
  exact (hu.jump S h e).finite.div_const _

private theorem two_legs (hu : Square u) (s : MeasurableSet S)
    (hh : 0 < h) (he : ‖e‖ ≤ 1) {z : E} (hz : ‖z‖ < h) :
    mass (jump S u h e) ≤ 2 * (shift S u z + shift S u (-z + h • e)) := by
  have len : ‖h • e‖ ≤ h := by
    rw [norm_smul_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le he
  have i₁ := hu.integrable s z
  have i₂ : Integrable (fun x => increment S u (-z + h • e) (x + z) ^ 2) :=
    (hu.integrable s (-z + h • e)).comp_add_right z
  unfold shift
  rw [← integral_add_right_eq_self (fun x => increment S u (-z + h • e) x ^ 2) z,
    ← integral_add i₁ i₂, ← integral_const_mul]
  apply integral_mono (hu.jump S h e).finite ((i₁.add i₂).const_mul 2)
  intro x
  change jump S u h e x ^ 2 ≤
    2 * (increment S u z x ^ 2 + increment S u (-z + h • e) (x + z) ^ 2)
  by_cases hx : x ∈ deep S h
  · have x₀ : x ∈ S := by
      simpa using interior hx (z := 0) (by rw [norm_zero]; positivity)
    have x₁ := interior hx (z := z) (by linarith)
    have x₂ := interior hx (z := h • e) (by linarith)
    have eq : x + z + (-z + h • e) = x + h • e := by abel
    simp only [jump, indicator_of_mem hx, increment, x₀, x₁, eq, x₂, and_self, ↓reduceIte]
    linarith only [sq_nonneg (u (x + z) - u x - (u (x + h • e) - u (x + z)))]
  · rw [jump, indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem jump_bound (hu : Square u) (s : MeasurableSet S)
    (hh : 0 < h) (he : ‖e‖ ≤ 1) :
    volume.real (ball (0 : E) h) * mass (jump S u h e) ≤ 4 * scatter S u (2 * h) := by
  let D := closedBall (0 : E) (2 * h)
  let F := D.indicator (shift S u)
  let J := mass (jump S u h e)
  have finite : volume D ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have int : Integrable F := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    apply (integrableOn_const (C := 4 * mass u) finite).mono'
      (hu.meas_shift s).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (shift_nonneg _ _ _)]
    exact shift_bound hu s z
  have eq : (∫ z, F z) = scatter S u (2 * h) := by
    apply integral_congr_ae
    filter_upwards with z
    simp only [F, D, indicator, mem_closedBall, dist_zero_right]
  let G (z : E) := F (z + h • e)
  let N := LinearIsometryEquiv.neg ℝ (E := E)
  have ig : Integrable G := int.comp_add_right _
  have ni : Integrable (fun z => G (-z)) :=
    (N.measurePreserving.integrable_comp_emb N.toHomeomorph.measurableEmbedding).mpr ig
  have neg : (∫ z, G (-z)) = ∫ z, G z :=
    N.measurePreserving.integral_comp N.toHomeomorph.measurableEmbedding _
  have ib : Integrable ((ball (0 : E) h).indicator (fun _ => J)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have bound : ∀ z, (ball (0 : E) h).indicator (fun _ => J) z ≤ 2 * (F z + G (-z)) := by
    intro z
    by_cases hz : z ∈ ball (0 : E) h
    · rw [indicator_of_mem hz]
      have small := mem_ball_zero_iff.mp hz
      have d₁ : z ∈ D := mem_closedBall_zero_iff.mpr (by linarith)
      have d₂ : -z + h • e ∈ D := by
        apply mem_closedBall_zero_iff.mpr
        apply (norm_add_le _ _).trans
        rw [norm_neg, norm_smul_of_nonneg hh.le]
        linarith only [small, mul_le_of_le_one_right hh.le he]
      rw [show F z = shift S u z from indicator_of_mem d₁ _,
        show G (-z) = shift S u (-z + h • e) from indicator_of_mem d₂ _]
      exact two_legs hu s hh he small
    · have pos (z : E) : 0 ≤ F z := indicator_nonneg (fun _ _ => shift_nonneg S u _) _
      rw [indicator_of_notMem hz]
      exact mul_nonneg zero_le_two (add_nonneg (pos z) (pos (-z + h • e)))
  have lower := integral_mono ib ((int.add ni).const_mul 2) bound
  change (∫ z, (ball (0 : E) h).indicator (fun _ => J) z) ≤
    ∫ z, 2 * (F z + G (-z)) at lower
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
    integral_const_mul, integral_add int ni, neg, eq] at lower
  have shifted : (∫ z, G z) = scatter S u (2 * h) := (integral_add_right_eq_self F _).trans eq
  rw [shifted] at lower
  exact lower.trans_eq (by ring)

theorem quotient_bound {k : ℝ → ℝ} {a c : ℝ}
    (core : Core k a c) (hh : 0 < h) (he : ‖e‖ ≤ 1)
    (hu : Square u) (s : MeasurableSet S) (hs : Convex ℝ S)
    (finite : FiniteEnergy S u k h) :
    mass (quotient S u h e) ≤
      (4 * (4 / a) ^ (finrank ℝ E + 2) / c / volume.real (ball (0 : E) 1)) *
        energy S u k h := by
  have size : a * h ≤ 2 * h :=
    mul_le_mul_of_nonneg_right (core.unit.trans one_le_two) hh.le
  have bound := (jump_bound hu s hh he).trans
    (mul_le_mul_of_nonneg_left (compare core hh size hu s hs finite) (by norm_num : (0 : ℝ) ≤ 4))
  have vol : volume.real (ball (0 : E) h) =
      h ^ finrank ℝ E * volume.real (ball (0 : E) 1) := by
    unfold Measure.real
    rw [Measure.addHaar_ball_of_pos _ _ hh, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [vol, show 2 * (2 * h) / a = 4 / a * h by ring,
    mul_pow, pow_add h (finrank ℝ E) 2] at bound
  have pos := ball_pos (0 : E) zero_lt_one
  have cp := core.lower
  have ap := core.radius
  have scale : mass (quotient S u h e) = mass (jump S u h e) / h ^ 2 := by
    simp only [mass, quotient, div_pow, integral_div]
  rw [scale]
  apply le_of_mul_le_mul_left _ (pow_pos hh (finrank ℝ E))
  field_simp at bound ⊢
  linarith only [bound]

end NonLocalLib.Kernel.BondScale
