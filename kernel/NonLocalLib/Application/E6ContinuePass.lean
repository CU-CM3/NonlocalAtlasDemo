module

public import NonLocalLib.Application.E6ContinueExistence
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Stability of the spatial test identity under bounded energy limits

The L¹ functional converges by domination. To identify its limit
with the gradient pairing we apply Fatou to every translated square.
This allows a.e. approximation with only a uniform gradient bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Density
open scoped ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {K B : ℝ} {f w : X → ℝ} {G H : Energy κ}

theorem pass (hκ : κ ≪ μ.prod μ) (hf : Integrable f μ) (hw : Lift κ w G)
    {g : ℕ → X → ℝ} {P : ℕ → Energy κ} (hp : ∀ n, Lift κ (g n) (P n))
    (hb : ∀ n x, |g n x| ≤ B) (hk : ∀ n, ‖P n‖^2 ≤ K)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (w x)))
    (he : ∀ n, E5Tests.dual μ f (g n) = ⟪H,P n⟫) :
    E5Tests.dual μ f w = ⟪H,G⟫ := by
  have hl : Tendsto (fun n => ⟪H,P n⟫) atTop (𝓝 (E5Tests.dual μ f w)) := by
    simp_rw [← he,E5Tests.dual]
    apply tendsto_integral_of_dominated_convergence (fun x => |f x| * B)
      (fun n => hf.aestronglyMeasurable.mul (hp n).meas.aestronglyMeasurable) (hf.abs.mul_const _)
    · exact fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
        exact mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg _)
    exact ht.mono fun x hx => hx.const_mul (f x)
  have h₀ (r : ℝ) : 2*r*(E5Tests.dual μ f w-⟪H,G⟫) ≤ K := by
    let V := r • H
    have ha : ∀ᵐ z ∂κ, Tendsto (fun n => ((P n - V) z)^2) atTop (𝓝 (((G - V) z)^2)) := by
      filter_upwards [E6TraceGraph.pairwise hκ ht,ae_all_iff.mpr fun n => (hp n).rep,
        hw.rep,ae_all_iff.mpr fun n => Lp.coeFn_sub (P n) V,Lp.coeFn_sub G V] with z h hP hG hd hd'
      rw [hd',Pi.sub_apply,hG]
      apply Filter.Tendsto.pow
      apply ((h.1.sub h.2).sub_const (V z)).congr'
      exact Eventually.of_forall fun n => by simp only [hd n,Pi.sub_apply,hP n,inc]
    have hi (n : ℕ) : Integrable (fun z => ((P n-V) z)^2) κ :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have h₁ (n : ℕ) : (∫ z, ((P n-V) z)^2 ∂κ) ≤ K-2*r*⟪H,P n⟫+‖V‖^2 := by
      rw [l2_sq,norm_sub_sq_real,show ⟪P n,V⟫ = r*⟪H,P n⟫ by
        rw [show V = r • H from rfl,real_inner_smul_right,real_inner_comm]]
      linarith only [hk n]
    have hr := (bounded_ae hi (fun _ _ => sq_nonneg _) h₁
      (((hl.const_mul (2*r)).const_sub K).add_const (‖V‖^2))
      ((Lp.stronglyMeasurable _).measurable.pow_const _) ha).2
    rw [l2_sq,norm_sub_sq_real,show ⟪G,V⟫ = r*⟪H,G⟫ by
      rw [show V = r • H from rfl,real_inner_smul_right,real_inner_comm]] at hr
    linarith only [hr,sq_nonneg ‖G‖]
  by_contra hne
  let d := E5Tests.dual μ f w-⟪H,G⟫
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have h := h₀ ((|K|+1)/d)
  change 2*((|K|+1)/d)*d ≤ K at h
  rw [mul_assoc,div_mul_cancel₀ _ hd] at h
  linarith only [h,le_abs_self K,abs_nonneg K]

/-- The spatial distributional identity, initially on compact smooth tests. -/
def SmoothIdentity (μ : Measure X) (κ : Measure (X × X)) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : X → ℝ) (H : Energy κ) : Prop :=
  ∀ w : X → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → ∀ G, Lift κ w G →
    E5Tests.dual μ f w = ⟪H,G⟫

#print axioms pass

end Density

end NonLocalLib.Application.E6Continue
