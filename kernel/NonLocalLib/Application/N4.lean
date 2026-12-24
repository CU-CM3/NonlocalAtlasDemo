module

public import NonLocalLib.Kernel.Convergence
public import NonLocalLib.Kernel.Variational
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# N4 · Expansion of a fractional interaction radius

The source is the 2016 published version, pp. 1363–1380. The argument for
strong convergence below uses positivity of the discarded energy, so only
the tail on the fixed target has to vanish.
-/

public section

namespace NonLocalLib.Application.N4

open Filter Topology MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.Variational

variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : Filter ι}

-- claim: N4-result-2@1
/-- Lemma 11, p. 1372. For an integrable nonnegative full energy density q
on pairs, expansion of a distance cutoff gives the energy limit and
monotonic comparison to radius one and infinity. Equivalence of the
radius-one space with the full space remains an independent analytic input. -/
theorem truncatedEnergy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [l.IsCountablyGenerated] (q r : X → ℝ) (hq : Integrable q μ)
    (nonneg : ∀ᵐ x ∂μ, 0 ≤ q x) (hr : Measurable r)
    (R : ι → ℝ) (large : Tendsto R l atTop) :
    (∀ i, 1 ≤ R i →
      (∫ x, {y | r y ≤ 1}.indicator q x ∂μ) ≤
        (∫ x, {y | r y ≤ R i}.indicator q x ∂μ) ∧
      (∫ x, {y | r y ≤ R i}.indicator q x ∂μ) ≤ ∫ x, q x ∂μ) ∧
    Tendsto (fun i => ∫ x, {y | r y ≤ R i}.indicator q x ∂μ) l (𝓝 (∫ x, q x ∂μ)) := by
  have cut (a : ℝ) : Integrable ({y | r y ≤ a}.indicator q) μ :=
    hq.indicator (measurableSet_le hr measurable_const)
  constructor
  · intro i hi
    constructor
    · apply integral_mono_ae (cut 1) (cut (R i))
      filter_upwards [nonneg] with x hx
      by_cases h : r x ≤ 1
      · simp [Set.indicator, h, h.trans hi]
      · by_cases h' : r x ≤ R i <;> simp [Set.indicator, h, h', hx]
    · apply integral_mono_ae (cut (R i)) hq
      filter_upwards [nonneg] with x hx
      by_cases h : r x ≤ R i <;> simp [Set.indicator, h, hx]
  · refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖q x‖)
      (Eventually.of_forall (fun i => (cut (R i)).aestronglyMeasurable)) ?_ hq.norm ?_
    · refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
      by_cases h : r x ≤ R i <;> simp [Set.indicator, h]
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [large.eventually (eventually_ge_atTop (r x))] with i hi
      exact (Set.indicator_of_mem (show x ∈ {y | r y ≤ R i} from hi) q).symm

#print axioms truncatedEnergy

-- claim: N4-result-3@1
/-- Lemma 12, p. 1372. Convert a uniform bound on truncated energies
into compactness with limits in the full energy space's image. Requires
the lower comparison and compactness of the images of full closed balls,
as supplied by the relevant Hilbert embedding in the concrete problem. -/
theorem energyCompactness [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : E →L[ℝ] H) (compact : ∀ R, IsCompact (J '' Metric.closedBall (0 : E) R))
    (u : ℕ → E) (a : ℕ → E → ℝ) {c M : ℝ} (hc : 0 < c)
    (lower : ∀ n x, c * ‖x‖ ^ 2 ≤ a n x)
    (bounded : ∀ n, a n (u n) ≤ M) :
    CompactAlong (fun n => J (u n)) (Set.range J) := by
  have h : CompactAlong (fun n => J (u n))
      (J '' Metric.closedBall (0 : E) (Real.sqrt (M / c))) := by
    apply CompactAt.of_isCompact (compact _)
    refine Eventually.of_forall fun n => ⟨u n, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hc, mul_comm]
    exact (lower n _).trans (bounded n)
  intro φ hφ
  obtain ⟨ψ, w, hψ, ⟨v, _, hv⟩, lim⟩ := h φ hφ
  exact ⟨ψ, w, hψ, ⟨v, hv⟩, lim⟩

#print axioms energyCompactness

variable [CompleteSpace E]

-- claim: N4-result-4@1
/-- Theorem 14, pp. 1373–1374. Construct unique solutions and prove strong
energy convergence using the missing energy of the fixed limit solution.
The common Hilbert realization, symmetry, uniform comparison and convergence
of fixed energies must be verified for the fractional forms. -/
theorem continuousLimit (A : E →L[ℝ] E →L[ℝ] ℝ) (B : ι → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : IsCoercive A) (hB : ∀ i, IsCoercive (B i))
    (symA : ∀ x y, A x y = A y x) (symB : ∀ i x y, B i x y = B i y x)
    (energy : ∀ x, A x x = ‖x‖ ^ 2) (dom : ∀ i x, B i x x ≤ A x x)
    {c : ℝ} (hc : 0 < c) (coercive : ∀ i x, c * ‖x‖ ^ 2 ≤ B i x x)
    (tail : ∀ x, Tendsto (fun i => B i x x) l (𝓝 (A x x))) (ℓ : StrongDual ℝ E) :
    (∀ i, ∃! u, ∀ v, B i u v = ℓ v) ∧ (∃! u, ∀ v, A u v = ℓ v) ∧
    Tendsto (fun i => solve (B i) (hB i) ℓ) l (𝓝 (solve A hA ℓ)) := by
  refine ⟨fun i => Variational.existsUnique (B i) (hB i) ℓ,
    Variational.existsUnique A hA ℓ, ?_⟩
  refine truncation_converges A B symA symB energy dom hc coercive
    (solve A hA ℓ) _ (fun _ => solve A hA ℓ) ?_ (tail _) tendsto_const_nhds
  intro i
  rw [solve_apply, solve_apply]

#print axioms continuousLimit

-- claim: N4-result-6@1
/-- Theorem 15, p. 1375. In the fixed truncated energy inner product the
constructed Galerkin solution has best-approximation constant one. The
finite element density assertion (14) is represented by vanishing distance
to the complete trial spaces along the chosen refinement. -/
theorem bestApproximation (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : IsCoercive A)
    (energy : ∀ u v, A u v = inner ℝ u v) (ℓ : StrongDual ℝ E)
    (W : ι → Submodule ℝ E) [∀ i, CompleteSpace (W i)]
    (dense : Tendsto (fun i => Metric.infDist (solve A hA ℓ) (W i : Set E)) l (𝓝 0)) :
    (∀ i, ‖(galerkin A hA (W i) ℓ : E) - solve A hA ℓ‖ ≤
        Metric.infDist (solve A hA ℓ) (W i : Set E)) ∧
    Tendsto (fun i => (galerkin A hA (W i) ℓ : E)) l (𝓝 (solve A hA ℓ)) := by
  have lower (x : E) : 1 * ‖x‖ ^ 2 ≤ A x x := by
    rw [energy, real_inner_self_eq_norm_sq, one_mul]
  have upper (x y : E) : |A x y| ≤ 1 * ‖x‖ * ‖y‖ := by
    rw [energy, one_mul]
    exact abs_real_inner_le_norm _ _
  refine ⟨fun i => ?_, galerkin_converges A hA W ℓ zero_lt_one zero_lt_one lower upper dense⟩
  simpa only [div_one, one_mul] using
    galerkin_bound A hA (W i) ℓ zero_lt_one zero_lt_one lower upper

#print axioms bestApproximation

omit [CompleteSpace E] in
-- claim: N4-result-7@1
/-- Theorem 17, equation (16), p. 1376. Holding the trial space fixed,
test both discrete equations on their solution difference. The strong
limit is the full-energy discrete solution at that same resolution.
The bounds and tail convergence of the fractional forms remain inputs. -/
theorem fixedTrialLimit (A : E →L[ℝ] E →L[ℝ] ℝ) (B : ι → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : IsCoercive A) (hB : ∀ i, IsCoercive (B i))
    (symA : ∀ x y, A x y = A y x) (symB : ∀ i x y, B i x y = B i y x)
    (energy : ∀ x, A x x = ‖x‖ ^ 2) (dom : ∀ i x, B i x x ≤ A x x)
    {c : ℝ} (hc : 0 < c) (coercive : ∀ i x, c * ‖x‖ ^ 2 ≤ B i x x)
    (tail : ∀ x, Tendsto (fun i => B i x x) l (𝓝 (A x x))) (ℓ : StrongDual ℝ E)
    (W : Submodule ℝ E) [CompleteSpace W] :
    Tendsto (fun i => (galerkin (B i) (hB i) W ℓ : E)) l (𝓝 (galerkin A hA W ℓ : E)) := by
  refine truncation_converges A B symA symB energy dom hc coercive
    (galerkin A hA W ℓ : E) _ (fun _ => (galerkin A hA W ℓ : E)) ?_ (tail _) tendsto_const_nhds
  intro i
  have hm := W.sub_mem (galerkin (B i) (hB i) W ℓ).property (galerkin A hA W ℓ).property
  rw [galerkin_apply _ _ _ _ _ hm, galerkin_apply _ _ _ _ _ hm]

#print axioms fixedTrialLimit

-- claim: N4-result-1@2
/-- Theorem 16, p. 1375, supporting the abstract's joint-limit statement.
Use arbitrary simultaneous paths of expanding radius and mesh refinement.
The proof needs a common energy space, positive discarded energy, uniform
coercivity and conforming approximants. Their realization by the fractional
kernel and the paper's meshes is outside this step. -/
theorem jointLimit (A : E →L[ℝ] E →L[ℝ] ℝ) (B : ι → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : IsCoercive A) (hB : ∀ i, IsCoercive (B i))
    (symA : ∀ x y, A x y = A y x) (symB : ∀ i x y, B i x y = B i y x)
    (energy : ∀ x, A x x = ‖x‖ ^ 2) (dom : ∀ i x, B i x x ≤ A x x)
    {c : ℝ} (hc : 0 < c) (coercive : ∀ i x, c * ‖x‖ ^ 2 ≤ B i x x)
    (tail : ∀ x, Tendsto (fun i => B i x x) l (𝓝 (A x x))) (ℓ : StrongDual ℝ E)
    (W : ι → Submodule ℝ E) [∀ i, CompleteSpace (W i)]
    (dense : ∃ v : ι → E, (∀ i, v i ∈ W i) ∧ Tendsto v l (𝓝 (solve A hA ℓ))) :
    Tendsto (fun i => (galerkin (B i) (hB i) (W i) ℓ : E)) l (𝓝 (solve A hA ℓ)) := by
  obtain ⟨v, hv, lim⟩ := dense
  refine truncation_converges A B symA symB energy dom hc coercive
    (solve A hA ℓ) _ v ?_ (tail _) lim
  intro i
  have hm := (W i).sub_mem (galerkin (B i) (hB i) (W i) ℓ).property (hv i)
  rw [galerkin_apply _ _ _ _ _ hm, solve_apply]

#print axioms jointLimit

end NonLocalLib.Application.N4
