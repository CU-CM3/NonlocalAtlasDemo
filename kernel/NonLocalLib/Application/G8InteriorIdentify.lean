module

public import NonLocalLib.Application.G8InteriorRepresentative
public import NonLocalLib.Application.G8InteriorHessian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keeping one representative for every interior ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]

omit [Nontrivial E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E]
  [MeasurableSpace E] [NormedSpace ℝ Y] [InnerProductSpace ℝ E] in
theorem Regular.continuous (h : Regular g Ω σ) (ha : 0 < σ) : ContinuousOn g Ω := by
  obtain ⟨M,hM,hm⟩ := h
  intro x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun y => M * ‖y-x‖^σ) (𝓝[Ω] x) (𝓝 0) := by
    have hc : Continuous (fun y => M * ‖y-x‖^σ) :=
      continuous_const.mul ((Real.continuous_rpow_const ha.le).comp
        (continuous_id.sub continuous_const).norm)
    simpa [Real.zero_rpow ha.ne'] using (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s:=Ω))
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hm x hx y hy) ht

omit [Nontrivial E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E]
  [MeasurableSpace E] [InnerProductSpace ℝ E] in
theorem Regular.scale (h : Regular g Ω σ) (hc : 0 < c) :
    Regular (fun x => c • g x) Ω σ := by
  obtain ⟨M,hM,hm⟩ := h
  refine ⟨c*M,mul_pos hc hM,fun x hx y hy => ?_⟩
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hc.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm x hx y hy) hc.le

theorem identify [CompleteSpace Y] (hg : Integrable g μ)
    (ho : IsOpen Ω) (hr : 0 < R) (hv : ContinuousOn P Ω)
    (ht : ∀ x ∈ Ω, Tendsto (fun i => avg μ g (rad R i) x) atTop (𝓝 (P x))) :
    EqOn (precise μ g) (fun x => (mass μ)⁻¹ • P x) Ω := by
  refine precise_on hg ?_ ho (continuousOn_const.smul hv)
  filter_upwards [ae_restrict_mem ho.measurableSet,
    ae_restrict_of_ae (average_points hg)] with x hx hh
  rw [tendsto_nhds_unique (ht x hx) (hh.comp (rad_lim_pos hr)),
    inv_smul_smul₀ (mass_pos μ).ne']

theorem gradient_continuous (h : Weak μ Ω u G F)
    (hr : 0 < R) (hr' : R ≤ 1) (hi : ball z (3*R) ⊆ Ω)
    (ha : 0 < σ) (ha' : σ < 1)
    (hk : 0 < K) (hs : ∀ᵐ y ∂μ.restrict (ball z (3*R)), ‖F y‖ ≤ K) :
    Regular (precise μ G) (ball z (R/2)) σ ∧
    ∀ x ∈ ball z (R/2), HasFDerivAt (precise μ u) (precise μ G x) x := by
  obtain ⟨ht,hh⟩ := grad_limit h hr hr' hi ha ha' hk hs
  have h₀ : ∃ x ∈ ball z (R/2), ∃ a,
      Tendsto (fun i => avg μ u (rad R i) x) atTop (𝓝 a) := by
    obtain ⟨x,hx,h₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (measure_ball_pos μ z (half_pos hr)).ne' (ae_restrict_of_ae (average_points h.value))
    exact ⟨x,hx,_,h₀.comp (rad_lim_pos hr)⟩
  have h₁ (i : ℕ) (x : E) (hx : x ∈ ball z (R/2)) :
      HasFDerivAt (avg μ u (rad R i)) (avg μ G (rad R i) x) x :=
    h.smoothed (rad_pos hr i) ((room' (rad_pos hr i) (rad_le hr i) hx).trans hi)
  obtain ⟨hu,hD⟩ := recover_derivative (f:=avg μ u ∘ rad R) isOpen_ball
    (convex_ball _ _).isPreconnected h₁ ht h₀
  have hG := identify h.grad isOpen_ball hr (hh.continuous ha) (fun x hx => ht.tendsto_at hx)
  have hU := identify (P:=limit (avg μ u ∘ rad R)) h.value isOpen_ball hr
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt) hu
  refine ⟨(hh.scale (inv_pos.mpr (mass_pos μ))).congr hG.symm,fun x hx => ?_⟩
  rw [hG hx]
  apply ((hD x hx).const_smul (mass μ)⁻¹).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hU hy

end NonLocalLib.Application.G8.Interior
