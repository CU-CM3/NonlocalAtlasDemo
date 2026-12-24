module

public import NonLocalLib.Kernel.Optimality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-!
# I4 · exact-data regularization

The theorem is a model of the Hilbert space argument in the existing
Atlas statement. The currently served manuscript did not reproduce the
archived file digest. No result is attributed to replacement bytes.
-/

public section

open Filter Topology Metric NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.I4

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A comparison estimate for any candidate y in the observation space.
When v is in the adjoint range this gives an explicit square-root rate. -/
theorem estimate (A : E →L[ℝ] H) (v w : E) {a : ℝ} (ha : 0 < a)
    (hw : IsMinOn (cost A (A v) a) Set.univ w) (y : H) :
    ‖v - w‖ ^ 2 ≤ ‖v - A.adjoint y‖ ^ 2 + a * ‖y‖ ^ 2 := by
  let d := v - w
  have h := (minimum_iff A (A v) a isClosed_univ (convex_univ : Convex ℝ (Set.univ : Set E))
    ha (Set.mem_univ w)).mp hw v (Set.mem_univ v)
  have eq : A w - A v = -A d := by rw [show d = v - w from rfl, map_sub, neg_sub]
  rw [eq, inner_neg_left, real_inner_self_eq_norm_sq] at h
  have decomp : ⟪w, d⟫ = ⟪v - A.adjoint y, d⟫ + ⟪y, A d⟫ - ‖d‖ ^ 2 := by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, sub_add_cancel,
      ← real_inner_self_eq_norm_sq, ← inner_sub_left, show v - d = w from sub_sub_cancel v w]
  have fine := sq_nonneg ‖v - A.adjoint y - d‖
  rw [norm_sub_sq_real] at fine
  have data := sq_nonneg ‖a • y - A d‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ha.le, mul_pow] at data
  change 0 ≤ -‖A d‖ ^ 2 + a * ⟪w, d⟫ at h
  rw [decomp] at h
  change ‖d‖ ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ ha
  linarith only [h, mul_nonneg ha.le fine, data, sq_nonneg ‖A d‖]

-- claim: I4-t2@1
/-- Model based only on the archived Atlas statement of Theorem 2.
The served file did not match the archived fingerprint. For an injective
bounded Hilbert space observation map, construct unique exact-data
Tikhonov minimizers and prove strong convergence by density of the adjoint
range. Membership of the true v in the trial Hilbert space, the bounded
fractional map and unique continuation are inputs. The manuscript
version has not been independently matched. -/
theorem regularization (A : E →L[ℝ] H) (inj : Function.Injective A) (v : E) :
    (∃! w, A w = A v) ∧
    (∀ a > 0, ∃! w, IsMinOn (cost A (A v) a) Set.univ w) ∧
    ∀ w : ℝ → E, (∀ a > 0, IsMinOn (cost A (A v) a) Set.univ (w a)) →
      Tendsto w (𝓝[>] 0) (𝓝 v) := by
  refine ⟨⟨v, rfl, fun _ h => inj h⟩, ?_, ?_⟩
  · intro a ha
    simpa only [Set.mem_univ, true_and] using
      existsUnique_minimum A (A v) a Set.univ_nonempty isClosed_univ convex_univ ha
  intro w hw
  have ker : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr inj
  have dense : DenseRange A.adjoint := by
    intro x
    change x ∈ A.adjoint.range.topologicalClosure
    rw [← A.orthogonal_ker, ker]
    simp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy⟩ := dense.exists_dist_lt v (half_pos hε)
  rw [dist_eq_norm] at hy
  have first := pow_lt_pow_left₀ hy (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  have small : Tendsto (fun a : ℝ => a * ‖y‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const (‖y‖ ^ 2)
  filter_upwards [self_mem_nhdsWithin, small.eventually (gt_mem_nhds
    (half_pos (pow_pos hε 2)))] with a ha bound
  rw [dist_comm, dist_eq_norm]
  have step := estimate A v (w a) ha (hw a ha) y
  nlinarith only [step, first, bound, hε, norm_nonneg (v - w a)]

#print axioms regularization

end NonLocalLib.Application.I4
