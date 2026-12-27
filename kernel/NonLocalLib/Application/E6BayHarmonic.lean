module

public import NonLocalLib.Application.E6BayIntegrated
public import NonLocalLib.Application.E6BayOptimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eliminate the zero-trace component of a cylinder evolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Mild E6StepMoment E6EulerGrid E6EulerContinuity
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}
    {P G : H} {f u v : bounded ν} {s : ℝ≥0}

variable {R : Flow (bounded ν)} {w : ℝ → Lp ℝ 1 ν} {a t r : ℝ}

variable {q : ℝ≥0 → bounded ν} {W : Curve H} {b : ℝ}

theorem optimal_ae [CompleteSpace H] (he : Equation T c q W) (hc : 0 < c)
    (ht : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), T (W t) = state hm (q t.toNNReal)) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Optimal T (state hm (q t.toNNReal)) (W t) := by
  let K := LinearMap.ker T.toLinearMap
  let _ : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  let P : ℝ → H := fun t => K.starProjection (W t)
  have hp (t : ℝ) : P t ∈ K := K.starProjection_apply_mem _
  have hP : MemLp P 2 volume := (Lp.memLp W).continuousLinearMap_comp K.starProjection
  have h₀ := he P (fun _ => 0) (fun _ => 0) hP (fun t => hp t) (by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_empty (X := ℝ))
      simp) (fun t => hasDerivAt_const t _)
    continuous_const
  have hx (t : ℝ) : ⟪W t,P t⟫ = ‖P t‖^2 := by
    have hz := (Submodule.mem_orthogonal' _ _).mp (Submodule.sub_starProjection_mem_orthogonal
      (K := K) (W t)) _ (hp t)
    rw [inner_sub_left] at hz
    exact (sub_eq_zero.mp hz).trans (real_inner_self_eq_norm_sq _)
  simp only [inner_zero_right,integral_zero,hx] at h₀
  have hz : (fun t => ‖P t‖^2) =ᵐ[volume] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mp hP)).mp
    exact (mul_eq_zero.mp h₀.symm).resolve_left hc.ne'
  filter_upwards [ht,ae_restrict_of_ae hz] with t ht' ht₀
  have ha : P t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht₀)
  have hb : W t - P t ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (W t)
  rw [ha,sub_zero] at hb
  exact ⟨ht',fun z hz => (Submodule.mem_orthogonal' _ _).mp hb z hz⟩

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
