module

public import NonLocalLib.Application.I8
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open MeasureTheory Set NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace

/-!
# I8 · Projection conditions for both exterior control problems

The pair measure and weighted difference encode the weak fractional
energy of the specified state space. The exterior measure is Lebesgue
for (4.1) and κ dx for (5.1). No positive lower bound on κ is used.
-/

namespace NonLocalLib.Application.I8.Projection

noncomputable section

section ConvexCost

variable {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private theorem tangent {J : H → ℝ} {x : H} {D : StrongDual ℝ H}
    (cv : ConvexOn ℝ univ J) (diff : HasFDerivAt J D x) (y : H) :
    D (y - x) ≤ J y - J x := by
  let L : ℝ →ᵃ[ℝ] H := AffineMap.lineMap x y
  have hd : HasDerivAt L (y - x) 0 := by
    rw [show (L : ℝ → H) = (fun t => t • (y - x) + x) by
      funext t
      exact AffineMap.lineMap_apply x y t]
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).add_const x)
  have hj : HasFDerivAt J D (L 0) := by simpa [L] using diff
  have slope := (cv.comp_affineMap L).le_slope_of_hasDerivAt
    (x := 0) (y := 1) (mem_univ _) (mem_univ _) zero_lt_one (hj.comp_hasDerivAt _ hd)
  simpa [slope_def_field, L] using slope

/-- A supporting inequality for the differentiable convex cost supplies
the converse, including for controls on the boundary of the admissible set. -/
private theorem criterion {K : Set Z} (cv : Convex ℝ K) {z : Z} (hz : z ∈ K)
    {ξ : ℝ} (hξ : 0 < ξ) (S : Z →L[ℝ] H) (J : H → ℝ)
    (D : StrongDual ℝ H) (p : Z) (diff : HasFDerivAt J D (S z))
    (adj : ∀ v, D (S v) = ⟪p, v⟫) :
    (IsMinOn (fun v => J (S v) + ξ / 2 * ‖v‖ ^ 2) K z →
      ‖(-ξ⁻¹) • p - z‖ = ⨅ v : K, ‖(-ξ⁻¹) • p - (v : Z)‖) ∧
    (ConvexOn ℝ univ J →
      ‖(-ξ⁻¹) • p - z‖ = ⨅ v : K, ‖(-ξ⁻¹) • p - (v : Z)‖ →
      IsMinOn (fun v => J (S v) + ξ / 2 * ‖v‖ ^ 2) K z) := by
  refine ⟨projection_of_minimum cv hz hξ S J D p diff adj, ?_⟩
  intro convex proj
  have support (w : Z) (_ : w ∈ K) : ⟪p, w - z⟫ ≤ J (S w) - J (S z) := by
    rw [← adj, map_sub]
    exact tangent convex diff _
  rw [isMinOn_iff]
  intro w hw
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos hξ).le (sq_nonneg _))).trans
    (gap_of_projection cv hz hξ (fun v => J (S v)) p support proj w hw)

end ConvexCost

variable {E X Y Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Q}

local notation "H" => Lp ℝ 2 μ
local notation "Z" => Lp ℝ 2 ν

/-- On zero-exterior functions the normal derivative is the negative
interior integral with kernel C(N,s)/|x-y|^(N+2s). -/
def normal (μ : Measure X) (kernel : Y → X → ℝ) (u : Lp ℝ 2 μ) (y : Y) : ℝ :=
  -(∫ x, kernel y x * u x ∂μ)

-- claim: I8-result-4@1
/-- Lemma 4.2 and Theorem 4.3, pp. 15–16. D is the isometric pair
difference for the zero-exterior space with its fractional energy norm.
S satisfies the very-weak testing identity of Definition 3.3. Only the
indicated adjoint needs a square-integrable exterior normal derivative. -/
theorem dirichlet (D : E →ₗᵢ[ℝ] Lp ℝ 2 ρ) (I : E →L[ℝ] H)
    (kernel : Y → X → ℝ) (S : Z →L[ℝ] H)
    (state : ∀ (w : Z) (q : E) (g : H),
      (∀ v, (∫ t, ⟪D q t, D v t⟫ ∂ρ) = ⟪g, I v⟫) →
      ∀ N : Z, (⇑N =ᵐ[ν] normal μ kernel (I q)) → ⟪S w, g⟫ = -⟪w, N⟫)
    {K : Set Z} (cv : Convex ℝ K) {z : Z} (hz : z ∈ K)
    {ξ : ℝ} (hξ : 0 < ξ) (J : H → ℝ) (d : H)
    (diff : HasFDerivAt J (InnerProductSpace.toDual ℝ H d) (S z))
    (finite : ∀ p : E, (∀ v, (∫ t, ⟪D p t, D v t⟫ ∂ρ) = ⟪d, I v⟫) →
      MemLp (normal μ kernel (I p)) 2 ν) :
    ∃ (p : E) (N : Z),
      (∀ v, (∫ t, ⟪D p t, D v t⟫ ∂ρ) = ⟪d, I v⟫) ∧
      (⇑N =ᵐ[ν] normal μ kernel (I p)) ∧ (∀ w, ⟪d, S w⟫ = -⟪N, w⟫) ∧
      (IsMinOn (fun v => J (S v) + ξ / 2 * ‖v‖ ^ 2) K z →
        ‖ξ⁻¹ • N - z‖ = ⨅ v : K, ‖ξ⁻¹ • N - (v : Z)‖) ∧
      (ConvexOn ℝ univ J →
        ‖ξ⁻¹ • N - z‖ = ⨅ v : K, ‖ξ⁻¹ • N - (v : Z)‖ →
        IsMinOn (fun v => J (S v) + ξ / 2 * ‖v‖ ^ 2) K z) := by
  let B := (pivotLoad D.toContinuousLinearMap).comp D.toContinuousLinearMap
  have hc : IsCoercive B := by
    refine ⟨1, one_pos, fun v => ?_⟩
    change 1 * ‖v‖ * ‖v‖ ≤ ⟪D v, D v⟫
    rw [D.inner_map_map, real_inner_self_eq_norm_sq, one_mul, sq]
  let p := solve B hc (pivotLoad I d)
  have weak (v : E) : (∫ t, ⟪D p t, D v t⟫ ∂ρ) = ⟪d, I v⟫ :=
    (L2.inner_def _ _).symm.trans (pivotSolution_apply I B hc d v)
  let N := (finite p weak).toLp _
  have repr : ⇑N =ᵐ[ν] normal μ kernel (I p) := (finite p weak).coeFn_toLp
  have pair (w : Z) : ⟪d, S w⟫ = -⟪N, w⟫ := by
    rw [real_inner_comm, state w p d weak N repr, real_inner_comm w N]
  refine ⟨p, N, weak, repr, pair, ?_⟩
  have adj (w : Z) : (InnerProductSpace.toDual ℝ H d) (S w) = ⟪-N, w⟫ := by
    rw [inner_neg_left]
    exact pair w
  simpa only [neg_smul, smul_neg, neg_neg] using
    criterion cv hz hξ S J _ (-N) diff adj

#print axioms dirichlet

-- claim: I8-result-5@1
/-- Lemma 5.2 and Theorem 5.3, pp. 18–19. The Robin energy norm
combines the weighted difference D on the interacting pairs with the
exterior restriction R in L²(κ dx). I is the interior restriction.
Construct the state and adjoint and prove the converse for convex J. -/
theorem robin (D : E →L[ℝ] Lp ℝ 2 ρ) (I : E →L[ℝ] H) (R : E →L[ℝ] Z)
    (normDef : ∀ u, ‖D u‖ ^ 2 + ‖R u‖ ^ 2 = ‖u‖ ^ 2)
    {K : Set Z} (cv : Convex ℝ K) {z : Z} (hz : z ∈ K)
    {ξ : ℝ} (hξ : 0 < ξ) (J : H → ℝ) (d : H) :
    ∃ (U : Z →L[ℝ] E) (p : E),
      (∀ w v, (∫ t, ⟪D (U w) t, D v t⟫ ∂ρ) + ⟪R (U w), R v⟫ = ⟪w, R v⟫) ∧
      (∀ v, (∫ t, ⟪D p t, D v t⟫ ∂ρ) + ⟪R p, R v⟫ = ⟪d, I v⟫) ∧
      (∀ w, ⟪d, I (U w)⟫ = ⟪R p, w⟫) ∧
      (HasFDerivAt J (InnerProductSpace.toDual ℝ H d) (I (U z)) →
        (IsMinOn (fun v => J (I (U v)) + ξ / 2 * ‖v‖ ^ 2) K z →
          ‖(-ξ⁻¹) • R p - z‖ = ⨅ v : K, ‖(-ξ⁻¹) • R p - (v : Z)‖) ∧
        (ConvexOn ℝ univ J →
          ‖(-ξ⁻¹) • R p - z‖ = ⨅ v : K, ‖(-ξ⁻¹) • R p - (v : Z)‖ →
          IsMinOn (fun v => J (I (U v)) + ξ / 2 * ‖v‖ ^ 2) K z)) := by
  let B := (pivotLoad D).comp D + (pivotLoad R).comp R
  have form (u v : E) : B u v = ⟪D u, D v⟫ + ⟪R u, R v⟫ := rfl
  have hc : IsCoercive B := by
    refine ⟨1, one_pos, fun v => ?_⟩
    rw [form, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, normDef, one_mul, sq]
  have sym (u v : E) : B u v = B v u := by
    rw [form, form, real_inner_comm (D v) (D u), real_inner_comm (R v) (R u)]
  let U := (solve B hc).comp (pivotLoad R)
  let p := solve B hc (pivotLoad I d)
  have state (w : Z) (v : E) : B (U w) v = ⟪w, R v⟫ := pivotSolution_apply R B hc w v
  have adj (v : E) : B p v = ⟪d, I v⟫ := pivotSolution_apply I B hc _ _
  have repr (w : Z) : ⟪d, I (U w)⟫ = ⟪R p, w⟫ := by
    rw [← adj, sym, state, real_inner_comm]
  refine ⟨U, p, ?_, ?_, repr, fun diff =>
    criterion cv hz hξ (I.comp U) J _ (R p) diff repr⟩
  · intro w v
    rw [← L2.inner_def, ← form, state]
  · intro v
    rw [← L2.inner_def, ← form, adj]

#print axioms robin

end

end NonLocalLib.Application.I8.Projection
