module

public import NonLocalLib.Kernel.FractionalPointwise
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Principal value and centered second difference

Exclude the same ball on both sides before adding the translated integrals.
Convergence uses the integrable second difference and permits all 0 < s < 1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace NonLocalLib.Kernel.Fractional

open Increment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def exclude (ε : ℝ) (g : E → ℂ) (z : E) : ℂ :=
  if ε < ‖z‖ then g z else 0

def oneSide (s : ℝ) (f : E → ℂ) (x z : E) : ℂ :=
  (weight (2*s) z : ℂ) * (f x - f (x+z))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normalized singular integral with a ball removed, in increment coordinates. -/
def truncatedIntegral (s : ℝ) (e : E) (f : E → ℂ) (x : E) (ε : ℝ) : ℂ :=
  (symbol s e : ℂ)⁻¹ * ∫ z, exclude ε (oneSide s f x) z

theorem exclude_limit {g : E → ℂ} (h : Integrable g) (h0 : g 0 = 0) :
    Tendsto (fun ε => ∫ z, exclude ε g z) (𝓝[>] 0) (𝓝 (∫ z, g z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖) _ _ h.norm
  · filter_upwards with z
    by_cases hz : z = 0
    · simp [hz, exclude, h0]
    · apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hz)] with ε hε
      rw [exclude, ite_eq_left hε.2]
  · filter_upwards with ε
    exact h.1.indicator (measurableSet_lt measurable_const measurable_norm)
  · filter_upwards with ε
    filter_upwards with z
    unfold exclude
    split <;> simp

variable [Nontrivial E] {s ε : ℝ}

theorem oneSide_integrable (hs : 0 < s) (hs' : s < 1) (hε : 0 < ε)
    (f : SchwartzMap E ℂ) (x : E) : Integrable (exclude ε (oneSide s f x)) := by
  let B := 2 * SchwartzMap.seminorm ℝ 0 0 f
  have hb : 0 ≤ B := mul_nonneg (by norm_num) (apply_nonneg _ _)
  let g := fun z : E => if ε < ‖z‖ then B else 0
  have hg : Integrable (fun z => weight (2*s) z * g z) := by
    apply quadratic_integrable hs hs' (div_nonneg hb (sq_nonneg ε)) hb
    · exact (measurable_const.ite (measurableSet_lt measurable_const measurable_norm)
        measurable_const).aestronglyMeasurable
    · intro z _
      unfold g
      split_ifs with h
      · rw [Real.norm_of_nonneg hb]
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hε)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h.le 2) hb
      · rw [norm_zero]
        positivity
    · intro z _
      unfold g
      split <;> simp [Real.norm_of_nonneg hb, hb]
  have hmeas : Measurable (oneSide s f x) := by
    have hf := f.continuous
    have hw := weight_measurable (E := E) (2*s)
    unfold oneSide
    fun_prop
  have hm : AEStronglyMeasurable (exclude ε (oneSide s f x)) :=
    hmeas.aestronglyMeasurable.indicator (measurableSet_lt measurable_const measurable_norm)
  apply hg.mono' hm
  filter_upwards with z
  unfold exclude g
  split_ifs
  · rw [oneSide, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
    unfold B
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (SchwartzMap.norm_le_seminorm ℝ f x)
      (SchwartzMap.norm_le_seminorm ℝ f (x+z)))
  · simp

/-- Symmetrization for one fixed exclusion radius, before passage to the limit. -/
theorem truncate_identity (hs : 0 < s) (hs' : s < 1) (hε : 0 < ε)
    (e : E) (f : SchwartzMap E ℂ) (x : E) :
    truncatedIntegral s e f x ε = (2 * (symbol s e : ℂ))⁻¹ *
      ∫ z, exclude ε (fun t => centered s f t x) z := by
  let g := exclude ε (oneSide s f x)
  have hi : Integrable g := oneSide_integrable hs hs' hε f x
  have hn : Integrable (fun z => g (-z)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  have he (z : E) : exclude ε (fun t => centered s f t x) z = g z + g (-z) := by
    unfold g exclude
    rw [norm_neg]
    split
    · simp only [centered, second, diff, oneSide, weight, norm_neg, neg_add_cancel_right]
      ring
    · simp
  simp_rw [he]
  rw [integral_add hi hn, integral_neg_eq_self g volume]
  change (symbol s e : ℂ)⁻¹ * (∫ z, g z) = _
  rw [mul_inv]
  ring

/-- The principal value exists at every point and equals the centered integral. -/
theorem principal_value (hs : 0 < s) (hs' : s < 1) (e : E) (f : SchwartzMap E ℂ) (x : E) :
    Tendsto (truncatedIntegral s e f x) (𝓝[>] 0) (𝓝 (laplace s e f x)) := by
  have h0 : centered s f 0 x = 0 := by simp [centered, second, diff]
  have ht := exclude_limit (centered_at hs hs' f x) h0
  apply (ht.const_mul (2 * (symbol s e : ℂ))⁻¹).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (truncate_identity hs hs' hε e f x).symm

end NonLocalLib.Kernel.Fractional
