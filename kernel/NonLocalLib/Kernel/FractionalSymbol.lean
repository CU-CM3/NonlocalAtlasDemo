module

public import NonLocalLib.Kernel.Fractional
public import NonLocalLib.Kernel.Symbol
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fractional symbol in Euclidean space

The quadratic cancellation at zero and bounded far field are treated independently
of the Fourier transform. A reflection gives isotropy and Haar scaling gives the
exact power of the frequency.
-/

@[expose] public section
noncomputable section

open MeasureTheory Module Real Set Topology Filter
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Fractional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weight_nonneg (s : ℝ) (z : E) : 0 ≤ weight s z :=
  Real.rpow_nonneg (norm_nonneg _) _

variable [MeasurableSpace E] [BorelSpace E]

theorem weight_measurable (s : ℝ) : Measurable (weight s : E → ℝ) := by
  unfold weight
  fun_prop

variable [FiniteDimensional ℝ E] [Nontrivial E] {s : ℝ}

/-- A reusable cancellation test. The order of the singular weight is 2s.
For positive s below one the earlier first-order majorant suffices. -/
theorem quadratic_integrable (hs : 0 < s) (hs' : s < 1) {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) {f : E → ℝ} (hf : AEStronglyMeasurable f)
    (hnear : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ L * ‖z‖ ^ 2)
    (hfar : ∀ z, 1 < ‖z‖ → ‖f z‖ ≤ B) :
    Integrable (fun z => weight (2*s) z * f z) := by
  apply (majorant_integrable (μ := (volume : Measure E)) hs hs' 1 L (B/2)).mono'
    ((weight_measurable _).aestronglyMeasurable.mul hf)
  filter_upwards with z
  rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (weight_nonneg _ _), majorant,
    one_mul, mul_comm]
  split_ifs with h
  · apply (mul_le_mul_of_nonneg_right (hnear z h) (weight_nonneg _ _)).trans
    rw [weight, mul_assoc, mul_assoc L ‖z‖]
    apply mul_le_mul_of_nonneg_left _ hL
    rcases eq_or_ne ‖z‖ 0 with hz | hz
    · simp [hz]
    have hp := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    rw [← Real.rpow_two, ← Real.rpow_add hp, mul_comm ‖z‖,
      ← Real.rpow_add_one hp.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hp h (by linarith)
  · have h' := lt_of_not_ge h
    rw [show 2 * (B / 2) = B by ring, weight]
    exact (mul_le_mul_of_nonneg_right (hfar z h') (weight_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h'.le (by linarith)) hB)

/-- Unnormalized multiplier density, in angular frequency coordinates. -/
def density (s : ℝ) (ξ z : E) : ℝ := weight (2*s) z * Symbol.gap ⟪ξ, z⟫

/-- The reciprocal of the symbol on a unit vector gives the normalization. -/
def symbol (s : ℝ) (ξ : E) : ℝ := ∫ z, density s ξ z

theorem density_integrable (hs : 0 < s) (hs' : s < 1) (ξ : E) :
    Integrable (density s ξ) := by
  apply quadratic_integrable hs hs' (sq_nonneg ‖ξ‖) (by norm_num : (0:ℝ) ≤ 2)
    (f := fun z => Symbol.gap ⟪ξ, z⟫)
  · unfold Symbol.gap
    fun_prop
  · intro z _
    rw [Real.norm_of_nonneg (Symbol.nonneg _), ← mul_pow]
    have hq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ z) 2
    rw [sq_abs] at hq
    exact (Symbol.upper _).trans (by linarith [sq_nonneg ⟪ξ, z⟫])
  · intro z _
    rw [Real.norm_of_nonneg (Symbol.nonneg _), Symbol.gap]
    linarith [Real.neg_one_le_cos ⟪ξ, z⟫]

/-- Strict positivity follows from a neighborhood of a phase equal to π,
which lies away from the singular point. -/
theorem symbol_unit_pos (hs : 0 < s) (hs' : s < 1) {e : E} (he : ‖e‖ = 1) :
    0 < symbol s e := by
  let x := π • e
  have hx : ‖x‖ = π := by simp [x, norm_smul, he, abs_of_pos Real.pi_pos]
  have hc : ContinuousAt (density s e) x := by
    apply ContinuousAt.mul
    · exact continuous_norm.continuousAt.rpow_const (Or.inl (hx.trans_ne Real.pi_pos.ne'))
    · unfold Symbol.gap
      fun_prop
  have hx' : 0 < density s e x := by
    have hint : ⟪e, x⟫ = π := by
      simp [x, real_inner_smul_right, he]
    rw [density, weight, hx, hint, Symbol.gap, Real.cos_pi]
    exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (by norm_num)
  have hn : 0 ≤ density s e := fun _ => mul_nonneg (weight_nonneg _ _) (Symbol.nonneg _)
  rw [symbol, integral_pos_iff_support_of_nonneg hn (density_integrable hs hs' e)]
  have hmem : Function.support (density s e) ∈ 𝓝 x :=
    Filter.mem_of_superset (hc.eventually_ne hx'.ne') (fun _ h => h)
  obtain ⟨O, hO, ho, hxO⟩ := mem_nhds_iff.mp hmem
  exact (ho.measure_pos volume ⟨x, hxO⟩).trans_le (measure_mono hO)

omit [Nontrivial E] in
theorem symbol_isotropic (s : ℝ) {ξ η : E} (h : ‖ξ‖ = ‖η‖) :
    symbol s ξ = symbol s η := by
  let R := (ℝ ∙ (ξ - η))ᗮ.reflection
  have exchange : R ξ = η := Submodule.reflection_sub h
  have change := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (density s η)
  simpa only [symbol, density, weight, ← exchange, R.norm_map, R.inner_map_map] using change

omit [Nontrivial E] in
theorem symbol_scale (s : ℝ) (ξ : E) {t : ℝ} (ht : 0 < t) :
    symbol s (t • ξ) = t ^ (2*s) * symbol s ξ := by
  let n := finrank ℝ E
  have hp (z : E) : density s (t • ξ) z =
      (t ^ n * t ^ (2*s)) * density s ξ (t • z) := by
    rw [density, density, weight, weight, norm_smul, Real.norm_of_nonneg ht.le,
      real_inner_smul_left, real_inner_smul_right, Real.mul_rpow ht.le (norm_nonneg _),
      show -(finrank ℝ E : ℝ) - 2*s = -((n : ℝ) + 2*s) by dsimp [n]; ring,
      Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_natCast]
    field_simp
  unfold symbol
  simp_rw [hp]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ t (hR := ht.le),
    smul_eq_mul]
  dsimp [n]
  field_simp

omit [Nontrivial E] in
theorem symbol_eq (hs : 0 < s) {e : E} (he : ‖e‖ = 1) (ξ : E) :
    symbol s ξ = ‖ξ‖ ^ (2*s) * symbol s e := by
  by_cases h : ξ = 0
  · simp [h, symbol, density, Symbol.gap, Real.zero_rpow (by positivity : 2*s ≠ 0)]
  rw [symbol_isotropic s (ξ := ξ) (η := ‖ξ‖ • e)
    (by simp [norm_smul, he]), symbol_scale _ _ (norm_pos_iff.mpr h)]

end NonLocalLib.Kernel.Fractional
