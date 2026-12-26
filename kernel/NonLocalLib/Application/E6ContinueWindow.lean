module

public import NonLocalLib.Application.E6ContinueQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A translated and dilated smooth cutoff

The fractional image of the cutoff is bounded by a constant times
R^(-σ), uniformly in the center. This controls the loss of localized
mass without assumptions on positivity of the evolved solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Linear

open E6StepRows E6StepIteration E6TimePairing Module Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c t s h R K δ : ℝ}
    {J : Resolver μ} {T : Flow (bounded μ)}

open E6Conservation E12Energy
open scoped ContDiff

structure Window (μ : Measure E) (σ c K R : ℝ) (z : E) (ψ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  range : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1
  inside : ∀ x, dist x z < R → ψ x = 1
  outside : ∀ x, 2*R ≤ dist x z → ψ x = 0
  flux : ∀ x, |E6Conservation.image μ (exponent E σ) c ψ x| ≤ R^(-σ)*K

theorem windows (μ : Measure E) [μ.IsAddHaarMeasure] (hσ : σ ∈ Ioo (0:ℝ) 2) (c : ℝ) :
    ∃ K > (0:ℝ), ∀ R > (0:ℝ), ∀ z : E, ∃ ψ, Window μ σ c K R z ψ := by
  let β : ContDiffBump (0:E) := ⟨1,2,zero_lt_one,by norm_num⟩
  have hg : Integrable (gain 2 (exponent E σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ.1) (add_lt_add_right hσ.2 _)
  have hd : ContDiff ℝ ∞ (β : E → ℝ) := β.contDiff
  obtain ⟨_,K,hK⟩ := image_control (hd.of_le (by norm_num)) β.hasCompactSupport
    (fun _ => (abs_of_nonneg β.nonneg).trans_le β.le_one) hg c
  refine ⟨|K|+1,by positivity,?_⟩
  intro R hR z
  let ψ := fun x => β (R⁻¹ • (x-z))
  have he (x : E) : dist (R⁻¹ • (x-z)) 0 = R⁻¹*dist x z := by
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),dist_eq_norm]
  have ho (x : E) (hx : 2*R ≤ dist x z) : ψ x = 0 := by
    apply β.zero_of_le_dist
    rw [he,le_inv_mul_iff₀ hR]
    change R*2 ≤ _
    rwa [mul_comm]
  have hk : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (2*R))
    intro x hx
    exact le_of_not_gt fun h => hx (ho x h.le)
  refine ⟨ψ,hd.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)),hk,
    fun _ => ⟨β.nonneg,β.le_one⟩,?_,ho,?_⟩
  · intro x hx
    apply β.one_of_mem_closedBall
    rw [mem_closedBall,he,inv_mul_le_iff₀ hR]
    change dist x z ≤ R*1
    rw [mul_one]
    exact hx.le
  intro x
  have eq : E6Conservation.image μ (exponent E σ) c ψ x =
      E6Conservation.image μ (exponent E σ) c (E6Conservation.scale R β) (x-z) := by
    unfold E6Conservation.image
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have h₁ : x+y-z = x-z+y := by abel
    have h₂ : x-y-z = x-z-y := by abel
    simp only [second,ψ,E6Conservation.scale,h₁,h₂]
  rw [eq,image_scale μ hR,abs_mul,abs_of_nonneg (rpow_nonneg hR.le (-σ))]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hR.le _)
  exact (hK _).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

#print axioms windows

end Linear

end NonLocalLib.Application.E6Continue
