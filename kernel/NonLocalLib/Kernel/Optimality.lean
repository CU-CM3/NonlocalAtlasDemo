module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed convex controls for a bounded state map

The reduced objective is twice the usual quadratic cost. Its minimizer
is found by projecting onto the graph of the scaled state-control pair in
the Hilbert product. The argument works for distinct control and observation
spaces, including exterior and weighted control spaces.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Optimality

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The variational inequality for a positive quadratic penalty is
equivalent to metric projection of the scaled negative adjoint. -/
theorem projection_iff {K : Set E} (cv : Convex ℝ K) {z : E} (hz : z ∈ K)
    {a : ℝ} (ha : 0 < a) (p : E) :
    (∀ w ∈ K, 0 ≤ ⟪p + a • z, w - z⟫) ↔
      ‖(-a⁻¹) • p - z‖ = ⨅ w : K, ‖(-a⁻¹) • p - (w : E)‖ := by
  rw [norm_eq_iInf_iff_real_inner_le_zero cv hz]
  have scale (w : E) :
      a * ⟪(-a⁻¹) • p - z, w - z⟫ = -⟪p + a • z, w - z⟫ := by
    rw [inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      mul_sub, ← mul_assoc, mul_neg, mul_inv_cancel₀ ha.ne']
    ring
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  symm
  rw [← mul_le_mul_iff_of_pos_left ha, mul_zero, scale, neg_nonpos]

/-- Differentiate the reduced cost along feasible directions. The sign of
the represented adjoint p is determined by the weak state pairing, so the
same projection theorem covers Dirichlet and Robin exterior controls. -/
theorem projection_of_minimum {K : Set E} (cv : Convex ℝ K)
    {z : E} (hz : z ∈ K) {a : ℝ} (ha : 0 < a)
    (S : E →L[ℝ] H) (J : H → ℝ) (D : H →L[ℝ] ℝ) (p : E)
    (deriv : HasFDerivAt J D (S z)) (adjoint : ∀ w, D (S w) = ⟪p, w⟫)
    (minimum : IsMinOn (fun w => J (S w) + a / 2 * ‖w‖ ^ 2) K z) :
    ‖(-a⁻¹) • p - z‖ = ⨅ w : K, ‖(-a⁻¹) • p - (w : E)‖ := by
  apply (projection_iff cv hz ha p).mp
  intro w hw
  have penalty := ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq).const_mul (a / 2)
  have diff := (deriv.comp z S.hasFDerivAt).add penalty
  have step := minimum.isLocalMinOn.hasFDerivWithinAt_nonneg diff.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (cv.segment_subset hz hw))
  change 0 ≤ D (S (w - z)) + a / 2 * (2 • ⟪z, w - z⟫) at step
  rw [adjoint, two_nsmul] at step
  rw [inner_add_left, real_inner_smul_left]
  linarith only [step]

/-- A supporting-plane inequality makes the projected control minimizing,
with an explicit cost gap on every feasible competitor. -/
theorem gap_of_projection {K : Set E} (cv : Convex ℝ K)
    {z : E} (hz : z ∈ K) {a : ℝ} (ha : 0 < a)
    (J : E → ℝ) (p : E) (support : ∀ w ∈ K, ⟪p, w - z⟫ ≤ J w - J z)
    (proj : ‖(-a⁻¹) • p - z‖ = ⨅ w : K, ‖(-a⁻¹) • p - (w : E)‖) (w : E) (hw : w ∈ K) :
    J z + a / 2 * ‖z‖ ^ 2 + a / 2 * ‖w - z‖ ^ 2 ≤ J w + a / 2 * ‖w‖ ^ 2 := by
  have vi := (projection_iff cv hz ha p).mpr proj w hw
  rw [inner_add_left, real_inner_smul_left] at vi
  have pen : ‖w‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, w - z⟫ + ‖w - z‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  rw [pen]
  linarith only [vi, support w hw]

/-- A common feasible set gives a Lipschitz bound for the projected
controls in terms of the adjoint discrepancy. -/
theorem control_bound {K : Set E} {z w p q : E} {a : ℝ} (ha : 0 < a)
    (hz : z ∈ K) (hw : w ∈ K)
    (first : ∀ v ∈ K, 0 ≤ ⟪p + a • z, v - z⟫)
    (second : ∀ v ∈ K, 0 ≤ ⟪q + a • w, v - w⟫) :
    ‖z - w‖ ≤ ‖p - q‖ / a := by
  have step : a * ‖z - w‖ ^ 2 ≤ ⟪q - p, z - w⟫ := by
    have h := first w hw
    rw [← neg_sub z w, inner_neg_right, neg_nonneg] at h
    have h' := sub_nonneg.mpr (h.trans (second z hz))
    rw [← inner_sub_left, add_sub_add_comm, ← smul_sub, ← neg_sub z w, smul_neg,
      inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h'
    linarith only [h']
  by_cases zero : z - w = 0
  · rw [zero, norm_zero]
    exact div_nonneg (norm_nonneg _) ha.le
  rw [le_div_iff₀ ha, mul_comm, norm_sub_rev p]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  rw [mul_assoc, ← sq]
  exact step.trans (real_inner_le_norm _ _)

variable (S : E →L[ℝ] H) (target : H) (a : ℝ)

/-- Twice the quadratic tracking cost. -/
def cost (z : E) : ℝ := ‖S z - target‖ ^ 2 + a * ‖z‖ ^ 2

/-- Variational inequality for the reduced objective. -/
def Stationary (K : Set E) (z : E) : Prop :=
  ∀ w ∈ K, 0 ≤ ⟪S z - target, S (w - z)⟫ + a * ⟪z, w - z⟫

/-- Expansion around a feasible point bounds the cost difference from below. -/
theorem cost_gap {K : Set E} {z w : E} (hz : Stationary S target a K z) (hw : w ∈ K) :
    ‖S (w - z)‖ ^ 2 + a * ‖w - z‖ ^ 2 ≤ cost S target a w - cost S target a z := by
  have state : S w - target = S z - target + S (w - z) := by
    rw [map_sub]
    abel
  have pen : ‖w‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, w - z⟫ + ‖w - z‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  unfold cost
  rw [state, norm_add_sq_real, pen]
  linarith only [hz w hw]

section Existence

variable [CompleteSpace E] [CompleteSpace H]

/-- Project (target, 0) onto the closed convex set of pairs (S z, √a z).
Positivity of the penalty makes the second coordinate invertible. -/
theorem exists_stationary {K : Set E} (ne : K.Nonempty)
    (closed : IsClosed K) (cv : Convex ℝ K) (ha : 0 < a) :
    ∃ z ∈ K, Stationary S target a K z := by
  let s := Real.sqrt a
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  let G : E → WithLp 2 (H × E) := fun z => WithLp.toLp 2 (S z, s • z)
  let y : WithLp 2 (H × E) := WithLp.toLp 2 (target, 0)
  have graph : G '' K =
      {x : WithLp 2 (H × E) | s⁻¹ • x.snd ∈ K} ∩
      {x : WithLp 2 (H × E) | S (s⁻¹ • x.snd) = x.fst} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change s⁻¹ • s • z ∈ K ∧ S (s⁻¹ • s • z) = S z
      rw [inv_smul_smul₀ hs]
      exact ⟨hz, rfl⟩
    · rintro ⟨hx, heq⟩
      refine ⟨s⁻¹ • x.snd, hx, ?_⟩
      change S (s⁻¹ • x.snd) = x.fst at heq
      unfold G
      rw [heq, smul_inv_smul₀ hs]
      rfl
  have closedGraph : IsClosed (G '' K) := by
    rw [graph]
    have snd : Continuous (fun x : WithLp 2 (H × E) => s⁻¹ • x.snd) :=
      continuous_const.smul (WithLp.sndL 2 ℝ H E).continuous
    exact (closed.preimage snd).inter
      (isClosed_eq (S.continuous.comp snd) (WithLp.fstL 2 ℝ H E).continuous)
  have convexGraph : Convex ℝ (G '' K) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ t r ht hr sum
    refine ⟨t • z + r • w, cv hz hw ht hr sum, ?_⟩
    unfold G
    rw [map_add, map_smul, map_smul, smul_add, smul_comm s t, smul_comm s r]
    rfl
  obtain ⟨_, ⟨z, hz, rfl⟩, proj⟩ :=
    exists_norm_eq_iInf_of_complete_convex (ne.image G) closedGraph.isComplete convexGraph y
  refine ⟨z, hz, ?_⟩
  intro w hw
  have step := (norm_eq_iInf_iff_real_inner_le_zero convexGraph
    (show G z ∈ G '' K from ⟨z, hz, rfl⟩)).mp proj (G w) ⟨w, hw, rfl⟩
  change ⟪target - S z, S w - S z⟫ + ⟪(0 : E) - s • z, s • w - s • z⟫ ≤ 0 at step
  have ss : s * s = a := by rw [← sq]; exact Real.sq_sqrt ha.le
  rw [← neg_sub (S z), inner_neg_left, ← map_sub, zero_sub, inner_neg_left, ← smul_sub,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ss] at step
  linarith only [step]

/-- The variational inequality characterizes every admissible minimum.
The proof also gives uniqueness without a compactness assumption on K. -/
theorem minimum_iff {K : Set E} (closed : IsClosed K) (cv : Convex ℝ K)
    (ha : 0 < a) {z : E} (hz : z ∈ K) :
    IsMinOn (cost S target a) K z ↔ Stationary S target a K z := by
  constructor
  · intro h
    obtain ⟨w, hw, vi⟩ := exists_stationary S target a ⟨z, hz⟩ closed cv ha
    have small := (cost_gap S target a vi hz).trans (sub_nonpos.mpr (h hw))
    have eq : z = w := by
      by_contra diff
      have pos := mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr diff)))
      exact (not_lt_of_ge small) (add_pos_of_nonneg_of_pos (sq_nonneg _) pos)
    exact eq.symm ▸ vi
  · intro h w hw
    exact sub_nonneg.mp ((add_nonneg (sq_nonneg _) (mul_nonneg ha.le (sq_nonneg _))).trans
      (cost_gap S target a h hw))

theorem existsUnique_minimum {K : Set E} (ne : K.Nonempty)
    (closed : IsClosed K) (cv : Convex ℝ K) (ha : 0 < a) :
    ∃! z, z ∈ K ∧ IsMinOn (cost S target a) K z := by
  obtain ⟨z, hz, vi⟩ := exists_stationary S target a ne closed cv ha
  refine ⟨z, ⟨hz, (minimum_iff S target a closed cv ha hz).mpr vi⟩, ?_⟩
  rintro w ⟨hw, best⟩
  have small := (cost_gap S target a vi hw).trans (sub_nonpos.mpr (best hz))
  by_contra diff
  have pos := mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr diff)))
  exact (not_lt_of_ge small) (add_pos_of_nonneg_of_pos (sq_nonneg _) pos)

end Existence

end NonLocalLib.Kernel.Optimality
