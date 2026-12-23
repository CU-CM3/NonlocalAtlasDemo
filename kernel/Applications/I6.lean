module

public import NonlocalKernel.Variational
public import NonlocalKernel.Optimality
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# I6 · Optimal control of fractional powers, 2015 author manuscript

The reduced cost is multiplied by two, which leaves its minimizers unchanged.
H is the control and observation space. The state in the extension problem
lives in a separate energy space E.
-/

public section

namespace Applications.I6

open NonlocalKernel.Optimality NonlocalKernel.Variational
open scoped RealInnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Existence

variable [CompleteSpace H]

-- claim: I6-t3-4@1
/-- Theorem 3.4, p. 7. Prove existence and uniqueness of the reduced
optimum and the necessary and sufficient state-adjoint inequality.
The fractional solution operator must be bounded and self-adjoint on
the observation space. Constructing it from the elliptic data is separate. -/
theorem fractionalControl (S : H →L[ℝ] H) (symm : S.IsSymmetric)
    (target : H) {μ : ℝ} (hμ : 0 < μ) {K : Set H}
    (ne : K.Nonempty) (closed : IsClosed K) (cv : Convex ℝ K) :
    (∃! z, z ∈ K ∧ IsMinOn (cost S target μ) K z) ∧
    ∀ z ∈ K, IsMinOn (cost S target μ) K z ↔
      ∀ w ∈ K, 0 ≤ ⟪μ • z + S (S z - target), w - z⟫ := by
  refine ⟨existsUnique_minimum S target μ ne closed cv hμ, ?_⟩
  intro z hz
  rw [minimum_iff S target μ closed cv hμ hz]
  unfold Stationary
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  have swap (x y : H) : ⟪S x, y⟫ = ⟪x, S y⟫ := symm x y
  rw [inner_add_left, real_inner_smul_left, swap (S z - target), add_comm]

#print axioms fractionalControl

-- claim: I6-t3-11@1
/-- Theorem 3.11, p. 9. Construct the extended state and adjoint from a
coercive symmetric form. Prove symmetry of the trace solution operator
and derive the constrained optimality system. The weighted space, bounded
trace and the form of (3.6)–(3.7) have to be realized separately. -/
theorem extendedControl [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (J : E →L[ℝ] H) (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (symm : ∀ u v, B u v = B v u) (target : H) {μ : ℝ} (hμ : 0 < μ)
    {K : Set H} (ne : K.Nonempty) (closed : IsClosed K) (cv : Convex ℝ K) :
    let U := (solve B hB).comp (pivotLoad J)
    let P := fun q => U (J (U q) - target)
    let S := J.comp U
    (∀ q v, B (U q) v = ⟪q, J v⟫) ∧
    (∀ q v, B (P q) v = ⟪J (U q) - target, J v⟫) ∧
    (∃! q, q ∈ K ∧ IsMinOn (cost S target μ) K q) ∧
    ∀ q ∈ K, IsMinOn (cost S target μ) K q ↔
      ∀ w ∈ K, 0 ≤ ⟪μ • q + J (P q), w - q⟫ := by
  let U := (solve B hB).comp (pivotLoad J)
  have weak (q : H) (v : E) : B (U q) v = ⟪q, J v⟫ := pivotSolution_apply J B hB _ _
  have self : (J.comp U).IsSymmetric := by
    intro x y
    change ⟪J (U x), y⟫ = ⟪x, J (U y)⟫
    rw [real_inner_comm y, ← weak, ← weak, symm]
  exact ⟨weak, fun q => weak (J (U q) - target),
    fractionalControl (J.comp U) self target hμ ne closed cv⟩

#print axioms extendedControl

-- claim: I6-t3-12@1
/-- Theorem 3.12, p. 9. If the original and traced state maps agree for
every feasible control, uniqueness forces equality of the controls and of
their states. The extension theorem giving the trace identity is an input. -/
theorem equivalentControls [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : H →L[ℝ] H) (U : H →L[ℝ] E) (J : E →L[ℝ] H) (target : H)
    {K : Set H} (closed : IsClosed K) (cv : Convex ℝ K)
    (trace : ∀ v ∈ K, S v = J (U v)) {μ : ℝ} (hμ : 0 < μ)
    (z q : H) (hz : z ∈ K) (hq : q ∈ K)
    (original : IsMinOn (cost S target μ) K z)
    (extended : IsMinOn (cost (J.comp U) target μ) K q) :
    z = q ∧ S z = J (U q) := by
  have same (v : H) (hv : v ∈ K) :
      cost S target μ v = cost (J.comp U) target μ v := by
    unfold cost
    rw [trace v hv]
    rfl
  have minimal : IsMinOn (cost S target μ) K q := by
    intro v hv
    change cost S target μ q ≤ cost S target μ v
    rw [same q hq, same v hv]
    exact extended hv
  have unique := existsUnique_minimum S target μ ⟨z, hz⟩ closed cv hμ
  have eq := unique.unique ⟨hz, original⟩ ⟨hq, minimal⟩
  exact ⟨eq, by rw [eq, trace q hq]⟩

#print axioms equivalentControls

end Existence

-- claim: I6-t5-10@1
/-- Theorem 5.10, pp. 16–17. Compare two optimal controls without a
smallness restriction on the discrete operator norm. Positivity of the
discrete state difference removes the unknown control from the right
side. The graded-mesh consistency rates for η and θ are still inputs. -/
theorem variationalError (S T : H →L[ℝ] H)
    (symS : S.IsSymmetric) (symT : T.IsSymmetric) (target : H) {μ : ℝ} (hμ : 0 < μ)
    {K : Set H} (z w : H) (hz : z ∈ K) (hw : w ∈ K)
    (first : Stationary S target μ K z) (second : Stationary T target μ K w)
    {η θ : ℝ} (state : ‖T z - S z‖ ≤ η)
    (adj : ‖T (S z - target) - S (S z - target)‖ ≤ θ) :
    ‖z - w‖ ≤ (‖T‖ * η + θ) / μ ∧
      ‖T w - S z‖ ≤ ‖T‖ * ((‖T‖ * η + θ) / μ) + η := by
  have h₁ := first w hw
  have h₂ := second z hz
  rw [← neg_sub z w, map_neg, inner_neg_right, inner_neg_right] at h₁
  have mono : ⟪T w - target, T (z - w)⟫ ≤ ⟪T z - target, T (z - w)⟫ := by
    apply sub_nonneg.mp
    rw [← inner_sub_left, sub_sub_sub_cancel_right, ← map_sub, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have step : μ * ‖z - w‖ ^ 2 ≤ ⟪T (T z - target) - S (S z - target), z - w⟫ := by
    have swapS (x y : H) : ⟪S x, y⟫ = ⟪x, S y⟫ := symS x y
    have swapT (x y : H) : ⟪T x, y⟫ = ⟪x, T y⟫ := symT x y
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left, swapT, swapS]
    linarith only [mono, h₁, h₂]
  have stable := norm_le_div_of_energy _ hμ (norm_nonneg _)
    (step.trans (real_inner_le_norm _ _))
  have discrepancy : ‖T (T z - target) - S (S z - target)‖ ≤ ‖T‖ * η + θ := by
    have eq : T (T z - target) - S (S z - target) =
        T (T z - S z) + (T (S z - target) - S (S z - target)) := by
      simp only [map_sub]
      abel
    rw [eq]
    exact (norm_add_le _ _).trans
      (add_le_add ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left state (norm_nonneg _))) adj)
  have control := stable.trans (div_le_div_of_nonneg_right discrepancy hμ.le)
  refine ⟨control, ?_⟩
  rw [← sub_add_sub_cancel (T w) (T z) (S z), ← map_sub T w z]
  rw [norm_sub_rev z w] at control
  exact (norm_add_le _ _).trans
    (add_le_add ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left control (norm_nonneg _))) state)

#print axioms variationalError

end Applications.I6
