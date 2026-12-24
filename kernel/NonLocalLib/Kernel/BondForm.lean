module

public import NonLocalLib.Kernel.BondBoundary
import Mathlib.Tactic.Positivity

/-!
# Returning to the original two-point integral

A single Fubini argument handles two kinds of volume restriction. In
the mean-zero model both endpoints are restricted. For the zero
extension only the first endpoint is restricted.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Metric Set Filter
open scoped Classical

namespace NonLocalLib.Kernel.BondScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S T : Set E} {u : E → ℝ} {k : ℝ → ℝ} {δ a c : ℝ}

/-- Two-point form with the second endpoint integrated first.
Unit support of the unscaled profile forces ‖y−x‖ ≤ δ. -/
def form (S T : Set E) (u : E → ℝ) (k : ℝ → ℝ) (δ : ℝ) :=
  ∫ x in S, ∫ y in T, k (‖y - x‖ / δ) / δ ^ (finrank ℝ E + 2) * (u y - u x) ^ 2

private def pair (S T : Set E) (u : E → ℝ) (k : ℝ → ℝ) (δ : ℝ) (z x : E) :=
  scaled (finrank ℝ E) k δ ‖z‖ *
    (if x ∈ S ∧ x + z ∈ T then (u (x + z) - u x) ^ 2 else 0)

private theorem swap (s : MeasurableSet S) (t : MeasurableSet T)
    (hu : Square u) (core : Core k a c) (meas : Measurable k) (hδ : 0 < δ)
    {G : E → ℝ} (marginal : ∀ z, (∫ x, pair S T u k δ z x) = G z)
    (finite : Integrable G) :
    (∫ z, G z) = form S T u k δ := by
  let F := pair S T u k δ
  have nonneg (z x : E) : 0 ≤ F z x := by
    apply mul_nonneg (core.scaled_nonneg hδ _ (norm_nonneg z))
    split <;> positivity
  have m : Measurable (Function.uncurry F) := by
    have add : Measurable (fun p : E × E => p.2 + p.1) := measurable_snd.add measurable_fst
    have w : Measurable (fun p : E × E => scaled (finrank ℝ E) k δ ‖p.1‖) :=
      (meas.comp (measurable_fst.norm.div_const δ)).div_const (δ ^ (finrank ℝ E + 2))
    exact w.mul (Measurable.ite ((measurable_snd s).inter (add t))
      (((hu.measurable.comp add).sub (hu.measurable.comp measurable_snd)).pow_const
        (2 : ℕ)) measurable_const)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff m.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with z
      have base := hu.integrable MeasurableSet.univ z
      simp only [increment, mem_univ, and_self, ↓reduceIte] at base
      have good : MeasurableSet {x : E | x ∈ S ∧ x + z ∈ T} :=
        s.inter ((measurable_id.add_const z) t)
      apply ((base.indicator good).const_mul (scaled (finrank ℝ E) k δ ‖z‖)).congr
      filter_upwards with x
      simp only [F, pair, Function.uncurry, indicator, mem_ofPred_eq]
    · apply finite.congr
      filter_upwards with z
      rw [← marginal]
      apply integral_congr_ae
      filter_upwards with x
      exact (Real.norm_of_nonneg (nonneg z x)).symm
  have eq : (∫ z, G z) = ∫ z, ∫ x, F z x := by
    exact integral_congr_ae (Eventually.of_forall fun z => (marginal z).symm)
  rw [eq, integral_integral_swap hi, form, ← integral_indicator s]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, ← integral_indicator t]
    conv_rhs => rw [← integral_add_left_eq_self _ x]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : x + z ∈ T <;> simp [F, pair, hx, hz, scaled]
  · simp [F, pair, hx]

theorem energy_eq_form (s : MeasurableSet S) (hu : Square u)
    (core : Core k a c) (meas : Measurable k) (hδ : 0 < δ)
    (finite : FiniteEnergy S u k δ) :
    energy S u k δ = form S S u k δ := by
  apply swap s s hu core meas hδ _ finite
  intro z
  unfold pair shift
  rw [integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold increment
  split <;> simp

theorem exterior_eq_form (s : MeasurableSet S) (hu : Square u)
    (core : Core k a c) (meas : Measurable k) (hδ : 0 < δ)
    (finite : Integrable (density S u k δ)) :
    exteriorEnergy S u k δ = form S univ u k δ := by
  apply swap s MeasurableSet.univ hu core meas hδ _ finite
  intro z
  unfold pair density source
  rw [integral_const_mul, ← integral_indicator s]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp [indicator]

/-- Physical form with the full open horizon ball as target. -/
def ballForm (S : Set E) (u : E → ℝ) (k : ℝ → ℝ) (δ : ℝ) :=
  ∫ x in S, ∫ y in ball x δ,
    k (‖y - x‖ / δ) / δ ^ (finrank ℝ E + 2) * (u y - u x) ^ 2

/-- The possible value of the profile at radius one is irrelevant
because the sphere has zero Lebesgue measure. -/
theorem exterior_eq_ballForm (s : MeasurableSet S) (hu : Square u)
    (core : Core k a c) (meas : Measurable k) (cut : ∀ r, 1 < r → k r = 0) (hδ : 0 < δ)
    (finite : Integrable (density S u k δ)) :
    exteriorEnergy S u k δ = ballForm S u k δ := by
  rw [exterior_eq_form s hu core meas hδ finite, form, ballForm]
  apply integral_congr_ae
  filter_upwards with x
  rw [setIntegral_univ, ← integral_indicator measurableSet_ball]
  have no : ∀ᵐ y ∂volume, dist y x ≠ δ := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact Measure.addHaar_sphere_of_ne_zero volume x hδ.ne'
  apply integral_congr_ae
  filter_upwards [no] with y hy
  rcases lt_or_gt_of_ne hy with near | far
  · rw [indicator_of_mem (mem_ball.mpr near)]
  · rw [indicator_of_notMem (mt mem_ball.mp far.not_gt)]
    rw [dist_eq_norm] at far
    rw [cut _ ((one_lt_div hδ).mpr far), zero_div, zero_mul]

end NonLocalLib.Kernel.BondScale
