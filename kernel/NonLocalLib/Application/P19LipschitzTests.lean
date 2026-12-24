module

public import NonLocalLib.Application.P19TestedForce
public import NonLocalLib.Application.P19Compact
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.P19.Steps

open NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P19Recovery (bounded bounded_closed)

/-!
# P19 · Test directions of bounded elastic cost

The zero extension of a compactly supported smooth test is Lipschitz.
A bond can contribute only if at least one endpoint is in the body.
This gives a uniform quadratic test bound on the whole-space law.
-/

variable {d : ℕ} {D : Set (Space d)} {σ : Measure (Pair d)}
    (B : Averages D σ) {u : Field D} {L : ℝ≥0}

def supported (D : Set (Space d)) (z : Pair d) := D.indicator (fun _ => (1:ℝ)) z.2

/-- Any genuine Lipschitz version of the zero-extended representative
will suffice. The null sets are immaterial in bond coordinates. -/
def Test (σ : Measure (Pair d)) (u : Field D) (L : ℝ≥0) :=
  ∃ w : Space d → Space d, LipschitzWith L w ∧
    ∀ᵐ z ∂σ, D.indicator u z.2 = w z.2

include B

theorem test_jump (test : Test σ u L) {r : ℝ} (hp : 0 < r) :
    ∀ᵐ z ∂σ, quadratic r u z ≤ (L:ℝ)^2 * r := by
  obtain ⟨w,l,h⟩ := test
  filter_upwards [h,(B.bonds.translate r).quasiMeasurePreserving.ae h,
    B.bonds.size] with z i j k
  have a : |axialDifference r u z| ≤ L * (r*‖z.1‖) := by
    unfold axialDifference projection
    rw [j,i]
    change |⟪w (z.2 + r • z.1),e z.1⟫ - ⟪w z.2,e z.1⟫| ≤ _
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ k.1.ne',mul_one]
    have m := l.dist_le_mul (z.2+r • z.1) z.2
    rw [dist_eq_norm,dist_eq_norm (z.2+r • z.1),add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg hp.le] at m
    exact m
  rw [quadratic,div_le_iff₀ (mul_pos hp k.1),← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) a 2).trans (by
    rw [mul_pow,sq (r * ‖z.1‖),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le k.2) (sq_nonneg _))
      (mul_pos hp k.1).le)

omit B in
theorem test_support {r : ℝ} (hp : 0 < r) (z : Pair d)
    (q : quadratic r u z ≤ (L:ℝ)^2 * r) :
    quadratic r u z ≤ (L:ℝ)^2 * r * (supported D z + supported D (move r z)) := by
  have s (y : Pair d) : 0 ≤ supported D y :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases x : z.2 ∈ D
  · refine q.trans (le_mul_of_one_le_right (by positivity) ?_)
    exact (show 1 = supported D z by rw [supported,indicator_of_mem x]).le.trans
      (le_add_of_nonneg_right (s _))
  by_cases y : (move r z).2 ∈ D
  · refine q.trans (le_mul_of_one_le_right (by positivity) ?_)
    exact (show 1 = supported D (move r z) by rw [supported,indicator_of_mem y]).le.trans
      (le_add_of_nonneg_left (s _))
  simp only [quadratic,axialDifference,projection,supported,indicator_of_notMem x,
    indicator_of_notMem y,inner_zero_left,sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,add_zero,mul_zero,le_refl]

theorem test_quadratic (test : Test σ u L)
    (i : Integrable (supported D) σ) {r : ℝ} (hp : 0 < r) :
    quadraticEnergy σ r u ≤ (L:ℝ)^2 * (2 * ∫ z, supported D z ∂σ) := by
  have j := (B.bonds.translate r).integrable_comp_of_integrable i
  have a : ∀ᵐ z ∂σ, quadratic r u z ≤
      (L:ℝ)^2 * r * (supported D z + supported D (move r z)) :=
    (test_jump B test hp).mono (fun z hz => test_support hp z hz)
  have e := integral_mono_of_nonneg
    (Eventually.of_forall (fun z => show 0 ≤ quadratic r u z from
      div_nonneg (sq_nonneg _) (mul_nonneg hp.le (norm_nonneg _))))
    ((i.add j).const_mul ((L:ℝ)^2 * r)) a
  rw [quadraticEnergy,div_le_iff₀ hp]
  refine e.trans_eq ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add i j]
  have q : (∫ z, (supported D ∘ move r) z ∂σ) = ∫ z, supported D z ∂σ :=
    invariant i (B.bonds.translate r)
  rw [q]
  ring

theorem test_integrable (test : Test σ u L)
    (i : Integrable (supported D) σ) {r : ℝ} (hp : 0 < r)
    (m : AEStronglyMeasurable (quadratic r u) σ) : Integrable (quadratic r u) σ := by
  have j := (B.bonds.translate r).integrable_comp_of_integrable i
  refine ((i.add j).const_mul ((L:ℝ)^2 * r)).mono' m ?_
  filter_upwards [test_jump B test hp] with z hz
  rw [Real.norm_of_nonneg (show 0 ≤ quadratic r u z from
    div_nonneg (sq_nonneg _) (mul_nonneg hp.le (norm_nonneg _)))]
  exact test_support hp z hz

theorem test_force {p : Law} {K M : ℝ} (kp : 0 ≤ K)
    (upper : ∀ x : ℝ, 0 ≤ x → p.f x ≤ K*x)
    (test : Test σ u L) (i : Integrable (supported D) σ)
    {r : ℝ} (hp : 0 < r) (j : ∀ v : Field D, Integrable (cost p r v) σ)
    (m : AEStronglyMeasurable (quadratic r u) σ)
    (v g : Field D) (h : fullEnergy σ p r v ≤ M)
    (diff : HasFDerivAt (fullEnergy σ p r) (innerSL ℝ g) v) :
    |⟪g,u⟫| ≤ M + 2*K*((L:ℝ)^2 * (2 * ∫ z, supported D z ∂σ)) := by
  exact (B.force upper hp j v u g (test_integrable B test i hp m) diff).trans
    (add_le_add h (mul_le_mul_of_nonneg_left (test_quadratic B test i hp) (by positivity)))

#print axioms test_force

end NonLocalLib.Application.P19.Steps
end
