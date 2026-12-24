module

public import NonLocalLib.Kernel.BondPairs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two normalizations for the long-bond argument

On a bounded set, a fixed exterior ball controls the mass of a zero
extension. On the unit interval one can instead subtract a zero mean.
The resulting constants are independent of the horizon.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Metric Set Filter
open scoped Classical

namespace NonLocalLib.Kernel.BondScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u : E → ℝ} {k : ℝ → ℝ} {a c δ : ℝ}

/-- Source integral for the volume-constrained model. Only the first
endpoint is restricted to Ω. -/
def source (Ω : Set E) (u : E → ℝ) (z : E) :=
  ∫ x in Ω, (u (x + z) - u x) ^ 2

def density (Ω : Set E) (u : E → ℝ) (k : ℝ → ℝ) (δ : ℝ) (z : E) :=
  scaled (finrank ℝ E) k δ ‖z‖ * source Ω u z

def exteriorEnergy (Ω : Set E) (u : E → ℝ) (k : ℝ → ℝ) (δ : ℝ) :=
  ∫ z, density Ω u k δ z

/-- When both endpoints are exterior the contribution vanishes. The
opposite displacement accounts for bonds entering Ω. -/
theorem source_pair (s : MeasurableSet Ω) (hu : Square u)
    (outside : ∀ x ∉ Ω, u x = 0) (z : E) :
    shift univ u z ≤ source Ω u z + source Ω u (-z) := by
  let F (z : E) := Ω.indicator (fun x => (u (x + z) - u x) ^ 2)
  have hi (w : E) : Integrable (F w) := by
    have h := hu.integrable MeasurableSet.univ w
    simp only [increment, mem_univ, and_self, ↓reduceIte] at h
    exact h.indicator s
  have eq (w : E) : source Ω u w = ∫ x, F w x := (integral_indicator s).symm
  rw [eq, eq, ← integral_add_right_eq_self (F (-z)) z,
    ← integral_add (hi z) ((hi (-z)).comp_add_right z)]
  apply integral_mono (hu.integrable MeasurableSet.univ z)
    ((hi z).add ((hi (-z)).comp_add_right z))
  intro x
  change increment univ u z x ^ 2 ≤ F z x + F (-z) (x + z)
  by_cases hx : x ∈ Ω <;> by_cases hy : x + z ∈ Ω
  · simp [increment, F, hx, hy, sq_nonneg]
  · simp [increment, F, hx, hy]
  · simp [increment, F, hx, hy, add_neg_cancel_right, sub_sq_comm]
  · simp [increment, F, hx, hy, outside x hx, outside _ hy]

/-- Control the full-space energy by the one-sided source energy. -/
theorem exterior_compare (s : MeasurableSet Ω) (hu : Square u)
    (outside : ∀ x ∉ Ω, u x = 0) (core : Core k a c)
    (meas : Measurable k) (hδ : 0 < δ) (finite : Integrable (density Ω u k δ)) :
    FiniteEnergy univ u k δ ∧ energy univ u k δ ≤ 2 * exteriorEnergy Ω u k δ := by
  let R := LinearIsometryEquiv.neg ℝ (E := E)
  have hi : Integrable (fun z => density Ω u k δ (-z)) :=
    (R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mpr finite
  have neg : (∫ z, density Ω u k δ (-z)) = exteriorEnergy Ω u k δ :=
    R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding _
  have dom (z : E) : scaled (finrank ℝ E) k δ ‖z‖ * shift univ u z ≤
      density Ω u k δ z + density Ω u k δ (-z) := by
    rw [density, density, norm_neg, ← mul_add]
    exact mul_le_mul_of_nonneg_left (source_pair s hu outside z)
      (core.scaled_nonneg hδ _ (norm_nonneg _))
  have full : FiniteEnergy univ u k δ := by
    have ms : Measurable (fun z : E => scaled (finrank ℝ E) k δ ‖z‖) := by
      unfold scaled
      exact (meas.comp (measurable_norm.div_const _)).div_const _
    apply (finite.add hi).mono'
      ((ms.mul (hu.meas_shift MeasurableSet.univ)).aestronglyMeasurable)
    filter_upwards with z
    change ‖scaled (finrank ℝ E) k δ ‖z‖ * shift univ u z‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (core.scaled_nonneg hδ _ (norm_nonneg _)) (shift_nonneg _ _ _))]
    exact dom z
  refine ⟨full, ?_⟩
  have total : Integrable (fun z => density Ω u k δ z + density Ω u k δ (-z)) := finite.add hi
  have bound := integral_mono full total dom
  rw [integral_add finite hi, neg] at bound
  rw [two_mul]
  exact bound

theorem ball_pos (x : E) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' (measure_ball_lt_top.ne)

/-- A common exterior ball for every x in the containing ball. -/
theorem exterior_observation [Nontrivial E] (bounded : Bornology.IsBounded Ω) :
    ∃ R L : ℝ, 1 ≤ R ∧ 0 < L ∧
      ∀ u : E → ℝ, Square u → (∀ x ∉ Ω, u x = 0) →
        ∀ x, L * u x ^ 2 ≤ oscillation univ u R x := by
  obtain ⟨t, small⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp bounded
  let r := max 1 t
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have sub : Ω ⊆ closedBall 0 r := small.trans (closedBall_subset_closedBall (le_max_right _ _))
  obtain ⟨y, hy⟩ := exists_norm_eq E (show 0 ≤ r + 2 by positivity)
  refine ⟨2 * r + 3, volume.real (ball y 1), by linarith,
    ball_pos y zero_lt_one, fun v hv outside x => ?_⟩
  by_cases hx : x ∈ Ω
  · have hx' := mem_closedBall_zero_iff.mp (sub hx)
    have far (z : E) (hz : z ∈ ball y 1) : z ∉ Ω := by
      intro h
      have h₁ := mem_closedBall_zero_iff.mp (sub h)
      have h₂ := dist_triangle y z 0
      rw [dist_zero_right, hy, dist_zero_right, dist_comm y z] at h₂
      linarith only [h₁, h₂, mem_ball.mp hz]
    have close : ball y 1 ⊆ closedBall x (2 * r + 3) := by
      intro z hz
      have b := dist_triangle z y 0
      have t := dist_triangle z 0 x
      rw [dist_zero_right, dist_zero_right, hy] at b
      rw [dist_zero_right, dist_zero_left] at t
      exact mem_closedBall.mpr (by linarith only [mem_ball.mp hz, b, t, hx'])
    apply le_trans _ (cell hv MeasurableSet.univ measurableSet_ball (mem_univ x)
      (subset_univ _) close)
    apply le_of_eq
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    simp [outside z (far z hz)]
  · rw [outside x hx, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact oscillation_nonneg _ _ _ _

/-- Uniform zero-extension Poincaré estimate with only the source
integral over Ω. -/
theorem exterior_poincare [Nontrivial E] (s : MeasurableSet Ω) (bounded : Bornology.IsBounded Ω)
    (core : Core k a c) (meas : Measurable k) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1,
      ∀ u : E → ℝ, Square u → (∀ x ∉ Ω, u x = 0) → Integrable (density Ω u k δ) →
        mass u ≤ C * exteriorEnergy Ω u k δ := by
  obtain ⟨R, L, large, pos, lower⟩ := exterior_observation bounded
  let A := (2 * R / a) ^ (finrank ℝ E + 2) / c / L
  have ha := core.radius
  have hc := core.lower
  have hr := zero_lt_one.trans_le large
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * 2, by positivity, ?_⟩
  intro δ hδ v hv outside finite
  obtain ⟨hi, bound⟩ := exterior_compare s hv outside core meas hδ.1 finite
  have size := (mul_le_of_le_one_right ha.le hδ.2).trans (core.unit.trans large)
  apply (poincare core hδ.1 size hv MeasurableSet.univ convex_univ hi pos
    (lower v hv outside)).trans
  rw [mul_assoc A]
  exact mul_le_mul_of_nonneg_left bound hA.le

section Interval

local notation "J" => Ioo (0 : ℝ) 1

/-- A mean-zero interval admits a unit-radius observation about every
point. Completing the square uses the true mean, not an abstract gap. -/
theorem mean_observation {v : ℝ → ℝ} (hv : Square v) (outside : ∀ x ∉ J, v x = 0)
    (zero : (∫ x in J, v x) = 0) (x : ℝ) : 1 * v x ^ 2 ≤ oscillation J v 1 x := by
  by_cases hx : x ∈ J
  · have close : J ⊆ closedBall x 1 := by
      intro y hy
      rw [mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith only [hy.1, hx.2], by linarith only [hy.2, hx.1]⟩
    apply le_trans _ (cell hv measurableSet_Ioo measurableSet_Ioo hx (subset_refl _) close)
    have finite : volume J ≠ ⊤ := measure_Ioo_lt_top.ne
    have eq (y : ℝ) : (v y - v x) ^ 2 = v y ^ 2 - (2 * v x) * v y + v x ^ 2 := by ring
    simp_rw [eq]
    have h₁ : IntegrableOn (fun y => v y ^ 2) J := hv.finite.integrableOn
    have h₂ : IntegrableOn (fun y => (2 * v x) * v y) J := (hv.on_finite finite).const_mul _
    have h₃ : IntegrableOn (fun _ : ℝ => v x ^ 2) J := integrableOn_const finite
    have h₄ : IntegrableOn (fun y => v y ^ 2 - (2 * v x) * v y) J := h₁.sub h₂
    rw [integral_add h₄ h₃, integral_sub h₁ h₂, integral_const_mul, zero,
      setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, smul_eq_mul, sub_zero,
      mul_zero, sub_zero]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  · rw [outside x hx, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact oscillation_nonneg _ _ _ _

theorem mean_poincare (core : Core k a c) :
    ∃ C : ℝ, 1 < C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1,
      ∀ v : ℝ → ℝ, Square v → (∀ x ∉ J, v x = 0) → (∫ x in J, v x) = 0 →
        FiniteEnergy J v k δ → mass v ≤ C * energy J v k δ := by
  refine ⟨max 2 ((2 * 1 / a) ^ (finrank ℝ ℝ + 2) / c / 1),
    one_lt_two.trans_le (le_max_left _ _), ?_⟩
  intro δ hδ v hv out zero finite
  have size := (mul_le_of_le_one_right core.radius.le hδ.2).trans core.unit
  apply (poincare core hδ.1 size hv measurableSet_Ioo (convex_Ioo _ _) finite zero_lt_one
    (mean_observation hv out zero)).trans
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (energy_nonneg core hδ.1 _ _)

end Interval

end NonLocalLib.Kernel.BondScale
