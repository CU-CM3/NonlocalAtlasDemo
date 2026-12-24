module

public import NonLocalLib.Application.N4
public import NonLocalLib.Kernel.Energy
public import NonLocalLib.Kernel.WeakForm
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# N4 · Best approximation and the fixed-mesh limit

In the energy norm, the linear map D sending a zero extension to its
weighted pair difference is an isometry by definition. For the fractional
problem its weight is sqrt(C/2) times |x-y|^(-n/2-α). X is the measured
pair space. The first argument uses the fixed-radius pair measure, and
the second restricts the full pair measure at the actual distance cutoff.
-/

public section

namespace NonLocalLib.Application.N4.Cutoffs

open Filter Topology MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] {μ : Measure X}

private theorem pairIntegral (D : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (x y : E) :
    (∫ p, ⟪D x p, D y p⟫ ∂μ) = ⟪x, y⟫ := by
  rw [← L2.inner_def, D.inner_map_map]

-- claim: N4-result-6@1
/-- Theorem 15, p. 1375. For the two solutions at a given radius,
the best-approximation constant in the energy norm is one. Property
(14), expressed as convergence of conforming approximants, suffices. -/
theorem best {ι : Type*} {l : Filter ι} (D : E →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (W : ι → Submodule ℝ E) (f : E → ℝ) (u : E) (w : ι → E)
    (continuousEq : ∀ z, (∫ p, ⟪D u p, D z p⟫ ∂μ) = f z)
    (mem : ∀ i, w i ∈ W i)
    (discreteEq : ∀ i, ∀ z ∈ W i, (∫ p, ⟪D (w i) p, D z p⟫ ∂μ) = f z)
    (density : ∀ x : E, ∃ v : ι → E, (∀ i, v i ∈ W i) ∧ Tendsto v l (𝓝 x)) :
    (∀ i, ‖u - w i‖ = ⨅ z : W i, ‖u - (z : E)‖) ∧ Tendsto w l (𝓝 u) := by
  have g (i) : Energy.Galerkin (W i) u (w i) :=
    Energy.of_equations f (mem i)
      (fun z _ => (pairIntegral D u z).symm.trans (continuousEq z))
      (fun z hz => (pairIntegral D (w i) z).symm.trans (discreteEq i z hz))
  refine ⟨fun i => (g i).best_eq, ?_⟩
  obtain ⟨v, hv, hlim⟩ := density u
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hlim
  rw [norm_sub_rev, norm_sub_rev (v i)]
  exact (g i).best (hv i)

#print axioms best

noncomputable section

variable (D : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (r : X → ℝ)

private def form (R : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  let C := (WeakForm.restrictL μ {p | r p ≤ R}).comp D.toContinuousLinearMap
  (pivotLoad C).comp C

private theorem restrict (R : ℝ) (x y : E) :
    form D r R x y = ∫ p in {p | r p ≤ R}, ⟪D x p, D y p⟫ ∂μ := by
  let s := {p | r p ≤ R}
  change ⟪WeakForm.restrictL μ s (D x), WeakForm.restrictL μ s (D y)⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [WeakForm.restrictL_coe s (D x), WeakForm.restrictL_coe s (D y)]
    with p hx hy
  rw [hx, hy]

private theorem increase (x : E) : Monotone fun R => form D r R x x := by
  intro a b hab
  dsimp only
  rw [restrict, restrict]
  refine setIntegral_mono_set (L2.integrable_inner (𝕜 := ℝ) (D x) (D x)).integrableOn
    (.of_forall fun p => ?_) (.of_forall fun p hp => le_trans hp hab)
  exact real_inner_self_nonneg

private theorem pointwiseLimit (hr : Measurable r) (x : E) :
    Tendsto (fun R => form D r R x x) atTop (𝓝 ⟪x, x⟫) := by
  have h := (truncatedEnergy (fun p => ⟪D x p, D x p⟫) r
    (L2.integrable_inner (𝕜 := ℝ) (D x) (D x))
    (.of_forall fun _ => real_inner_self_nonneg) hr id tendsto_id).2
  rw [pairIntegral] at h
  refine h.congr' (.of_forall fun R => ?_)
  rw [integral_indicator (measurableSet_le hr measurable_const)]
  exact (restrict D r R x x).symm

/-- Uniform lower control follows on a fixed trial space by compactness
of its unit sphere. No radius-independent coercivity is postulated. -/
private theorem lower [FiniteDimensional ℝ E] (hr : Measurable r) :
    ∀ᶠ R in atTop, ∀ x : E, (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ form D r R x x := by
  let := FiniteDimensional.proper ℝ E
  have h := Monotone.tendstoUniformlyOn_of_forall_tendsto
    (F := fun R x => form D r R x x) (f := fun x => ⟪x, x⟫)
    (isCompact_sphere (0 : E) 1)
    (fun R => ((form D r R).continuous.clm_apply continuous_id).continuousOn)
    (fun x _ => increase D r x) (continuous_id.inner continuous_id).continuousOn
    (fun x _ => pointwiseLimit D r hr x)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (1 / 2) (by norm_num)] with R hR
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by simpa [y] using norm_smul_inv_norm (𝕜 := ℝ) hx
  have hy' := hR y (by simpa [Metric.mem_sphere] using hy)
  rw [Real.dist_eq, real_inner_self_eq_norm_sq, hy] at hy'
  have hb : 1 / 2 ≤ form D r R y y := by linarith only [(abs_lt.mp hy').2]
  dsimp only [y] at hb
  rw [map_smul, map_smul] at hb
  change 1 / 2 ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * form D r R x x) at hb
  have hp := norm_pos_iff.mpr hx
  field_simp at hb
  linarith

-- claim: N4-result-7@1
/-- Theorem 17, (16), p. 1376. E is the fixed finite-dimensional trial
space with its full energy norm. The cutoff is r(x,y) = |x-y|. Both
equations use the same load on E. Only sufficiently large radii matter. -/
theorem fixedMesh [FiniteDimensional ℝ E] (hr : Measurable r)
    (f : E → ℝ) (u : E) (w : ℝ → E)
    (full : ∀ z, (∫ p, ⟪D u p, D z p⟫ ∂μ) = f z)
    (discrete : ∀ᶠ R in atTop, ∀ z, (∫ p in {p | r p ≤ R}, ⟪D (w R) p, D z p⟫ ∂μ) = f z) :
    Tendsto w atTop (𝓝 u) := by
  let A := (pivotLoad D.toContinuousLinearMap).comp D.toContinuousLinearMap
  have idA (x y) : A x y = ⟪x, y⟫ := D.inner_map_map x y
  have symA (x y) : A x y = A y x := by rw [idA, idA, real_inner_comm]
  have symB (R x y) : form D r R x y = form D r R y x := by
    rw [restrict, restrict]
    exact integral_congr_ae (.of_forall fun p => real_inner_comm _ _)
  have energy (x) : A x x = ‖x‖ ^ 2 := (idA x x).trans (real_inner_self_eq_norm_sq x)
  have dom (R x) : form D r R x x ≤ A x x := by
    rw [idA, ← pairIntegral D, restrict]
    exact setIntegral_le_integral (L2.integrable_inner (𝕜 := ℝ) (D x) (D x))
      (.of_forall fun _ => real_inner_self_nonneg)
  have err : ∀ᶠ R in atTop, ‖w R - u‖ ^ 2 ≤ 4 * (⟪u, u⟫ - form D r R u u) := by
    filter_upwards [lower D r hr, discrete] with R hl hd
    have eq : form D r R (w R) (w R - u) = A u (w R - u) := by
      rw [restrict, hd, idA, ← pairIntegral D, full]
    have z := truncation_bound A (form D r R) symA (symB R) energy (dom R)
      (by norm_num : (0 : ℝ) < 1 / 2) hl u (w R) u eq
    rw [idA, sub_self, norm_zero] at z
    linarith
  have hzero : Tendsto (fun R => 4 * (⟪u, u⟫ - form D r R u u)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := ⟪u, u⟫)).sub (pointwiseLimit D r hr u)).const_mul 4
  have hs := squeeze_zero' (.of_forall fun _ => sq_nonneg _) err hzero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

#print axioms fixedMesh

end

end NonLocalLib.Application.N4.Cutoffs
