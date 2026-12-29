module
public import NonLocalLib.Kernel.ScalarExchange
public import NonLocalLib.Kernel.LocalScreenEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating a translated compact test and bounding its action by local variation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {f g u v : E → ℝ} {s t a b K M : ℝ} {y z p : E}

def reflected (g : E → ℝ) (y : E) := g (-y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reflected_good (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    ContDiff ℝ 1 (reflected g) ∧ HasCompactSupport (reflected g) :=
  ⟨hg.comp contDiff_id.neg,hk.comp_homeomorph (Homeomorph.neg E)⟩

theorem mix_at_zero (f g : E → ℝ) :
    mix f (reflected g) 0 = ∫ z, f z * g z := by
  change (∫ z, f z * g (-(0-z))) = _
  simp

theorem mix_derivative (hi : Integrable f volume) (hg : ContDiff ℝ 1 g)
    (hk : HasCompactSupport g) (y : E) :
    DifferentiableAt ℝ (mix f g) y ∧
    ∀ p, fderiv ℝ (mix f g) y p =
        ∫ z, f z * fderiv ℝ (fun t => g (y-t)) z (-p) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := hk.hasFDerivAt_convolution_right L hi.locallyIntegrable hg y
  refine ⟨h.differentiableAt,fun p => ?_⟩
  have hd (z : E) : fderiv ℝ (fun t => g (y-t)) z (-p) = fderiv ℝ g (y-z) p := by
    have h' := (hg.differentiable one_ne_zero (y-z)).hasFDerivAt
    refine (DFunLike.congr_fun (h'.comp z ((hasFDerivAt_id (𝕜:=ℝ) z).const_sub y)).fderiv (-p)).trans ?_
    change fderiv ℝ g (y-z) (- -p) = _
    rw [neg_neg]
  unfold mix
  rw [h.fderiv,convolution_precompR_apply L hi.locallyIntegrable (hk.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero)]
  simp only [hd]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shift_test_support (hs : tsupport g ⊆ ball x r) (hy : y ∈ closedBall (0:E) r) :
    tsupport (fun z => reflected g (y-z)) ⊆ closedBall x (2*r) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hm : -(y-z) ∈ Function.support g := hz
  rw [neg_sub] at hm
  have hd := mem_ball.mp (hs (subset_tsupport g hm))
  have hc : dist z (z-y) ≤ r := by
    rw [dist_eq_norm,sub_sub_cancel]
    simpa only [mem_closedBall,dist_zero_right] using hy
  exact mem_closedBall.mpr ((dist_triangle z (z-y) x).trans (by linarith))

theorem screening.mix_bound (h : screening f x s K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : 2*r ≤ s)
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g)
    (ht : tsupport g ⊆ ball x r) (hb : ∀ z, |g z| ≤ 1) (hy : y ∈ closedBall (0:E) r) :
    ‖fderiv ℝ (mix f (reflected g)) y‖ ≤ K * (2*r)^finrank ℝ E := by
  obtain ⟨hd,hc⟩ := reflected_good hg hk
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [(mix_derivative hi hd hc y).2 p,Real.norm_eq_abs]
  have hw := h (2*r) (by positivity) hs _ (hd.comp (contDiff_const.sub contDiff_id))
    (shift_test_support ht hy) 1 zero_le_one (fun _ => hb _) (-p)
  rwa [norm_neg,mul_one] at hw

#print axioms reflected_good
#print axioms mix_at_zero
#print axioms mix_derivative
#print axioms shift_test_support
#print axioms screening.mix_bound

end NonLocalLib.Kernel.Slicing
