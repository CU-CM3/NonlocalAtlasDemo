module

public import NonLocalLib.Kernel.Isotropic
public import NonLocalLib.Kernel.Consistency
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A normalized radial operator at any positive horizon

After changing the displacement to h z, the h⁻² scaling belongs to
the centered difference. At every stage the majorant is a multiple of
the integrable second moment. In particular all radii and points use
the same estimate on a smooth compactly supported test.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Module Laplacian Topology
open scoped ContDiff ENNReal

namespace NonLocalLib.Kernel.Horizon

open Directional Isotropic

/-- A uniform Taylor bound, reusable at variable radii. -/
structure Bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 3 v
  nonneg : 0 ≤ M
  value : ∀ x, |v x| ≤ M
  second : ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ M
  third : ∀ x, ‖iteratedFDeriv ℝ 3 v x‖ ≤ M

theorem bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v) :
    ∃ M, Bounds v M := by
  obtain ⟨M, pos, derivs⟩ := compact.exists_bound_iteratedFDeriv smooth 3
  refine ⟨M, smooth.of_le (by simp), pos, fun x => ?_, derivs 2 (by decide), derivs 3 le_rfl⟩
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using derivs 0 (by decide) x

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {v : E → ℝ} {M h : ℝ}

/-- Normalized diffusion on the extended test, with the sign of minus Δ. -/
def diffusion (k : ℝ → ℝ) (v : E → ℝ) (h : ℝ) (x : E) :=
  ∫ z : E, k ‖z‖ * difference v x h z

theorem weighted (p : Profile E k) (b : Bounds v M) (hh : 0 < h) (x z : E) :
    |k ‖z‖ * difference v x h z + k ‖z‖ * quad v x z| ≤
      M * h * (k ‖z‖ * ‖z‖ ^ 2) := by
  rcases le_or_gt ‖z‖ 1 with small | large
  · have pos := p.nonneg _ (norm_nonneg z)
    rw [← mul_add, abs_mul, abs_of_nonneg pos]
    have mon : ‖z‖ ^ 3 ≤ ‖z‖ ^ 2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) small
    apply le_trans (mul_le_mul_of_nonneg_left
      ((centered b.smooth b.third hh x z).trans (mul_le_mul_of_nonneg_left mon
        (mul_nonneg b.nonneg hh.le))) pos)
    exact le_of_eq (by ring)
  · simp [p.cutoff _ large]

theorem hessian_bound (p : Profile E k) (b : Bounds v M) (x z : E) :
    ‖k ‖z‖ * quad v x z‖ ≤ M * (k ‖z‖ * ‖z‖ ^ 2) := by
  have pos := p.nonneg _ (norm_nonneg z)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg pos, mul_left_comm M]
  exact mul_le_mul_of_nonneg_left ((quad_bound v x z).trans
    (mul_le_mul_of_nonneg_right (b.second x) (sq_nonneg _))) pos

theorem hessian_integrable (p : Profile E k) (b : Bounds v M) (x : E) :
    Integrable (fun z : E => k ‖z‖ * quad v x z) := by
  have c : Continuous (quad v x) := by unfold quad; fun_prop
  exact (p.finite.const_mul M).mono'
    (((p.measurable.comp measurable_norm).mul c.measurable).aestronglyMeasurable)
    (Eventually.of_forall (hessian_bound p b x))

theorem difference_bound (p : Profile E k) (b : Bounds v M) (hh : 0 < h) (x z : E) :
    ‖k ‖z‖ * difference v x h z‖ ≤ (M * h + M) * (k ‖z‖ * ‖z‖ ^ 2) := by
  have h₁ := weighted p b hh x z
  have h₂ := hessian_bound p b x z
  rw [Real.norm_eq_abs] at h₂ ⊢
  rcases abs_le.mp h₁ with ⟨l₁, r₁⟩
  rcases abs_le.mp h₂ with ⟨l₂, r₂⟩
  exact abs_le.mpr ⟨by linarith only [l₁, r₂], by linarith only [r₁, l₂]⟩

theorem difference_integrable (p : Profile E k) (b : Bounds v M) (hh : 0 < h) (x : E) :
    Integrable (fun z : E => k ‖z‖ * difference v x h z) := by
  have hv := b.smooth.continuous
  have c : Continuous (difference v x h) := by unfold difference; fun_prop
  exact (p.finite.const_mul (M * h + M)).mono'
    (((p.measurable.comp measurable_norm).mul c.measurable).aestronglyMeasurable)
    (Eventually.of_forall (difference_bound p b hh x))

theorem continuous_diffusion (p : Profile E k) (b : Bounds v M) (hh : 0 < h) :
    Continuous (diffusion k v h) := by
  have hv := b.smooth.continuous
  exact continuous_of_dominated
    (fun x => (difference_integrable p b hh x).aestronglyMeasurable)
    (fun x => Eventually.of_forall (difference_bound p b hh x))
    (p.finite.const_mul (M * h + M))
    (Eventually.of_forall fun z => by unfold difference; fun_prop)

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_laplacian (b : Bounds v M) : Continuous (Δ v) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hv := b.smooth.continuous_iteratedFDeriv (m := 2) (by norm_num)
  exact continuous_finsetSum _ fun _ _ => by fun_prop

/-- First-order consistency without a finite first moment. -/
theorem rate (p : Profile E k) (b : Bounds v M) (hh : 0 < h) (x : E) :
    |diffusion k v h x - (-(Δ v) x)| ≤ M * h * finrank ℝ E := by
  rw [sub_neg_eq_add, ← p.trace, diffusion,
    ← integral_add (difference_integrable p b hh x) (hessian_integrable p b x)]
  exact Consistency.integral_bound (mul_nonneg b.nonneg hh.le) p.finite
    p.normalized.le (Eventually.of_forall (weighted p b hh x))

theorem uniform (p : Profile E k) (b : Bounds v M) (hh : 0 < h)
    (small : h ≤ 1) (x : E) :
    |diffusion k v h x| ≤ 2 * M * finrank ℝ E := by
  rw [diffusion, ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (p.finite.const_mul (M * h + M))
    (Eventually.of_forall (difference_bound p b hh x)))
  rw [integral_const_mul, p.normalized]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_of_le_one_right b.nonneg small]) (Nat.cast_nonneg _)

/-- Moving points and shrinking radii may approach their limits independently. -/
theorem limit {ι : Type*} {l : Filter ι} {y : ι → E} {r : ι → ℝ} {x : E}
    (p : Profile E k) (b : Bounds v M) (hy : Tendsto y l (𝓝 x))
    (pos : ∀ᶠ i in l, 0 < r i) (shrinks : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => diffusion k v (r i) (y i)) l (𝓝 (-(Δ v) x)) := by
  have small : Tendsto (fun i => diffusion k v (r i) (y i) - (-(Δ v) (y i))) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => M * r i * finrank ℝ E)
    · filter_upwards [pos] with i hi
      rw [Real.norm_eq_abs]
      exact rate p b hi (y i)
    · simpa only [mul_zero, zero_mul] using
        (shrinks.const_mul M).mul_const (finrank ℝ E : ℝ)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    small.add (((continuous_laplacian b).tendsto x).comp hy).neg

/-- Integrability and a quantitative Lᵖ rate on every finite observation
measure. The membership assertion excludes a vacuous zero norm caused
by non-integrability or failure of measurability. -/
theorem lp_rate (p : Profile E k) (b : Bounds v M) (hh : 0 < h)
    (μ : Measure E) [IsFiniteMeasure μ] {q : ℝ≥0∞} (hq : q ≠ 0) (finite : q ≠ ⊤) :
    MemLp (fun x => diffusion k v h x - (-(Δ v) x)) q μ ∧
    lpNorm (fun x => diffusion k v h x - (-(Δ v) x)) q μ ≤
      M * h * finrank ℝ E * μ.real Set.univ ^ q.toReal⁻¹ := by
  have dom (x : E) : ‖diffusion k v h x - (-(Δ v) x)‖ ≤ M * h * finrank ℝ E := by
    rw [Real.norm_eq_abs]
    exact rate p b hh x
  have cont := (continuous_diffusion p b hh).sub (continuous_laplacian b).neg
  refine ⟨MemLp.of_bound cont.aestronglyMeasurable _ (Eventually.of_forall dom), ?_⟩
  apply (lpNorm_mono_real (memLp_const _) dom).trans_eq
  rw [lpNorm_const' hq finite, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (mul_nonneg b.nonneg hh.le) (Nat.cast_nonneg _)

theorem lp_limit (p : Profile E k) (b : Bounds v M)
    (μ : Measure E) [IsFiniteMeasure μ] {q : ℝ≥0∞} (hq : q ≠ 0) (finite : q ≠ ⊤) :
    Tendsto (fun h => lpNorm (fun x => diffusion k v h x - (-(Δ v) x)) q μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have idlim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim := ((idlim.const_mul M).mul_const (finrank ℝ E : ℝ)).mul_const
    (μ.real Set.univ ^ q.toReal⁻¹)
  simp only [mul_zero, zero_mul] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ lim
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (lp_rate p b hh μ hq finite).2

end NonLocalLib.Kernel.Horizon
