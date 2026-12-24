module

public import NonLocalLib.Kernel.DualBall
public import NonLocalLib.Kernel.CompactDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual projection on a product of Euclidean balls

The operator D maps vector fields to data and G is its negative adjoint.
For finite-dimensional fibers the feasible set is compact. The equality
case of the pointwise step estimate gives strict descent through the
endpoint of the stability interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.DualProduct
open Set Filter Topology DualBall
open scoped RealInnerProductSpace

abbrev Fields (I E : Type*) := PiLp 2 (fun _ : I => E)

variable {I E F : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def feasible (I E : Type*) [Fintype I] [NormedAddCommGroup E] : Set (Fields I E) :=
  {p | ∀ i, ‖p i‖ ≤ 1}

theorem compact [FiniteDimensional ℝ E] : IsCompact (feasible I E) := by
  have cl : IsClosed (feasible I E) := by
    change IsClosed {p : Fields I E | ∀ i, ‖p i‖ ≤ 1}
    rw [ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (PiLp.continuous_apply 2 (fun _ : I => E) i).norm continuous_const
  apply (isCompact_closedBall (0 : Fields I E) (Real.sqrt (Fintype.card I : ℝ))).of_isClosed_subset cl
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (pow_le_pow_left₀ (norm_nonneg _) (hp i) 2).trans (by norm_num)
    _ = _ := by simp

variable (D : Fields I E →L[ℝ] F) (G : F →L[ℝ] Fields I E) (b : F)
    (τ : ℝ)

def direction (p : Fields I E) := G (D p - b)

def update (p : Fields I E) : Fields I E :=
  WithLp.toLp 2 (fun i => step τ (p i) (direction D G b p i))

def objective (p : Fields I E) := ‖D p - b‖^2

omit [Fintype I] in
theorem continuous_update (ht : 0 < τ) : Continuous (update D G b τ) := by
  have hd : Continuous (direction D G b) := G.continuous.comp (D.continuous.sub continuous_const)
  refine (PiLp.continuous_toLp 2 (fun _ : I => E)).comp (continuous_pi fun i => ?_)
  have h := PiLp.continuous_apply 2 (fun _ : I => E) i
  have hc := h.comp hd
  have hden : Continuous (fun p => 1 + τ * ‖direction D G b p i‖) :=
    continuous_const.add (continuous_const.mul hc.norm)
  exact (hden.inv₀ (fun p => ne_of_gt (show 0 < 1 + τ * ‖direction D G b p i‖ by
    positivity))).smul (h.add (continuous_const.smul hc))

theorem invariant (ht : 0 < τ) :
    MapsTo (update D G b τ) (feasible I E) (feasible I E) :=
  fun _ hp i => inside ht (hp i) _

theorem row_descent (ht : 0 < τ) {p : Fields I E} (hp : p ∈ feasible I E)
    (hne : update D G b τ p ≠ p) :
    ‖update D G b τ p - p‖^2 < 2 * τ * ⟪update D G b τ p - p, direction D G b p⟫ := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro i _
    exact weak ht (hp i) _
  · have h : ∃ i, update D G b τ p i ≠ p i := by
      by_contra! he
      exact hne (PiLp.ext he)
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_univ _, strict ht (hp i) hi⟩

variable (adj : ∀ q y, ⟪D q, y⟫ = -⟪q, G y⟫)

include adj in
theorem descent (ht : 0 < τ) (hs : τ * ‖D‖ ^ 2 ≤ 1)
    (p : Fields I E) (hp : p ∈ feasible I E) (hne : update D G b τ p ≠ p) :
    objective D b (update D G b τ p) < objective D b p := by
  let q := update D G b τ p
  let d := q - p
  have hc := row_descent D G b τ ht hp hne
  change ‖d‖^2 < 2 * τ * ⟪d, G (D p - b)⟫ at hc
  have hd : τ * ‖D d‖^2 ≤ ‖d‖^2 := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm d) 2) ht.le).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) hs
  change ‖D q - b‖^2 < ‖D p - b‖^2
  have he : D q - b = D d + (D p - b) := by rw [show d = q - p from rfl, map_sub]; abel
  rw [he, norm_add_sq_real, adj]
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [hc, hd]

include adj in
theorem gap (ht : 0 < τ) {p : Fields I E} (fixed : update D G b τ p = p)
    (q : Fields I E) (hq : q ∈ feasible I E) :
    ‖D q - D p‖^2 ≤ objective D b q - objective D b p := by
  have he : ⟪q - p, G (D p - b)⟫ ≤ 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_nonpos
    intro i _
    let g := direction D G b p i
    have hi : step τ (p i) g = p i := congrArg (fun y : Fields I E => y i) fixed
    change ⟪q i - p i, g⟫ ≤ 0
    rw [inner_sub_left, contact ht hi, sub_nonpos]
    exact (inner_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hq i))
  have hd : D q - b = D (q - p) + (D p - b) := by rw [map_sub]; abel
  rw [objective, objective, hd, norm_add_sq_real, adj, map_sub]
  linarith only [he]

include adj in
theorem convergence [FiniteDimensional ℝ E] (ht : 0 < τ) (hs : τ * ‖D‖ ^ 2 ≤ 1)
    (p : ℕ → Fields I E) (init : p 0 = 0)
    (iter : ∀ n, p (n+1) = update D G b τ (p n)) :
    ∃ q ∈ feasible I E, update D G b τ q = q ∧
      Tendsto (fun n => D (p n)) atTop (𝓝 (D q)) := by
  have h0 : p 0 ∈ feasible I E := by
    intro i
    simp [init]
  have inv := invariant D G b τ ht
  have cf : Continuous (objective D b) := (D.continuous.sub continuous_const).norm.pow 2
  obtain ⟨q,hq,hf,lim⟩ := CompactDescent.stationary compact inv
    (continuous_update D G b τ ht) cf (fun _ _ => sq_nonneg _)
    (descent D G b τ adj ht hs) h0 iter
  exact ⟨q,hq,hf,CompactDescent.observable (CompactDescent.in_set inv h0 iter)
    (gap D G b τ adj ht hf) lim⟩

end NonLocalLib.Kernel.DualProduct
