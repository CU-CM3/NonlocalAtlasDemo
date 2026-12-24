module

public import NonLocalLib.Application.G2

/-!
# G2 · Recovering an image from an optimal flux

Gilboa and Osher, CAM 07-23, pp. 8, 10–11. Weighted Euclidean rows
give the discrete isotropic cost. The projection acts on the flux
divergence. Different optimal fluxes can produce the same image.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G2Recovery
open NonLocalLib.Kernel NonLocalLib.Kernel.GraphGradient NonLocalLib.Kernel.DualProduct
open NonLocalLib.Application.G2 Filter Topology
open scoped RealInnerProductSpace

variable {I : Type*} [Fintype I] (w : I → I → ℝ) (f : Image I) (a τ : ℝ)

def discrete (u : Image I) :=
  (∑ i, Real.sqrt (∑ j, (u j - u i)^2 * w i j)) + a * ∑ i, (u i - f i)^2

theorem cost_eq (hw : ∀ i j, 0 ≤ w i j) (u : Image I) :
    cost w f a u = discrete w f a u := by
  have rownorm (i : I) : ‖grad (root w) u i‖ =
      Real.sqrt (∑ j, (u j - u i)^2 * w i j) := by
    conv_lhs =>
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp only [grad_apply, mul_pow, root, Real.sq_sqrt (hw _ _)]
  simp only [cost, discrete, rownorm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]

-- claim: G2-t5-1@2
/-- Theorem 5.1. The divergence of the zero-start iterates in (5.3)
converges to that of a feasible fixed point minimizing the dual distance.
The recovered images converge to its explicit reconstruction, which is
the unique global minimizer of the discrete isotropic quadratic model.
The claim concerns the recovered image, not uniqueness of the flux. -/
theorem optimal_reconstruction (hw : ∀ i j, 0 ≤ w i j) (symm : ∀ i j, w j i = w i j)
    (ha : 0 < a) (ht : 0 < τ) (hs : τ ≤ 1 / ‖GraphGradient.div (root w)‖^2) :
    let D := GraphGradient.div (root w)
    let b := (2*a) • f
    ∃ p : EdgeField I, (∀ i, ‖p i‖ ≤ 1) ∧
      update D (grad (root w)) b τ p = p ∧
      (∀ q : EdgeField I, (∀ i, ‖q i‖ ≤ 1) → ‖D p - b‖^2 ≤ ‖D q - b‖^2) ∧
      Tendsto (fun n => D (iter w f a τ n)) atTop (𝓝 (D p)) ∧
      (let u := f - (2*a)⁻¹ • D p
       Tendsto (imageAt w f a τ) atTop (𝓝 u) ∧
       (∀ v, discrete w f a u ≤ discrete w f a v) ∧
       (∀ v, discrete w f a v ≤ discrete w f a u → v = u)) := by
  intro D b
  have small : τ * ‖D‖^2 ≤ 1 := by
    rcases (sq_nonneg ‖D‖).eq_or_lt with hz | hp
    · rw [← hz, mul_zero]; exact zero_le_one
    exact (le_div_iff₀ hp).mp hs
  have hr : ∀ i j, root w j i = root w i j :=
    fun i j => congrArg Real.sqrt (symm i j)
  obtain ⟨p,hp,fixp,hlim⟩ := convergence D (grad (root w)) b τ (adjoint _ hr) ht
    small (iter w f a τ) (by rw [iter]) (fun n => by rw [iter])
  refine ⟨p,hp,fixp,?_,hlim,?_⟩
  · intro q hq
    exact sub_nonneg.mp ((sq_nonneg _).trans
      (gap D (grad (root w)) b τ (adjoint _ hr) ht fixp q hq))
  intro u
  have hu : Tendsto (imageAt w f a τ) atTop (𝓝 u) :=
    tendsto_const_nhds.sub (hlim.const_smul ((2*a)⁻¹))
  obtain ⟨_,v,hv,minimum,unique⟩ := projection w f a τ hw symm ha ht small
  have eq : v = u := tendsto_nhds_unique hv hu
  subst v
  refine ⟨hu,fun z => ?_,fun z hz => ?_⟩
  · rw [← cost_eq w f a hw, ← cost_eq w f a hw]
    exact (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans (minimum z)
  · rw [← cost_eq w f a hw, ← cost_eq w f a hw] at hz
    exact unique z hz

#print axioms optimal_reconstruction

end NonLocalLib.Application.G2Recovery
