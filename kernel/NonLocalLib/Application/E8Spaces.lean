module

public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith

/-!
# E8 · Restriction, traces and dual estimates

Bonforte, Sire and Vázquez, Sections 7–8, PDF pp. 30, 31, 33, 35
and 38 of the 2015 journal version. The Banach-space statements
are used for a fixed exponent for which all norms are defined.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Spaces
open Set

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Infimal lift cost, used both for restrictions of Sobolev
functions and for the integral map of a J representation. -/
def cost (R : V →L[ℝ] W) (u : W) := sInf {c : ℝ | ∃ v, R v = u ∧ c = ‖v‖}

theorem cost_le (R : V →L[ℝ] W) {v : V} {u : W} (h : R v = u) :
    cost R u ≤ ‖v‖ := by
  apply csInf_le _ (show ‖v‖ ∈ {c : ℝ | ∃ v, R v = u ∧ c = ‖v‖} from ⟨v,h,rfl⟩)
  exact ⟨0, by rintro _ ⟨w,_,rfl⟩; exact norm_nonneg _⟩

-- claim: E8-t7-1@1
/-- The fixed-exponent implication (97) to (98). A contractive
restriction and lifts bounded by C yield both sides of the infimum
norm comparison. This does not construct the lifts or assert any
change from exponent two to another exponent. -/
theorem extension_cost (R : V →L[ℝ] W) (hr : ∀ v, ‖R v‖ ≤ ‖v‖)
    {u : W} {C : ℝ} (lift : ∃ v, R v = u ∧ ‖v‖ ≤ C * ‖u‖) :
    ‖u‖ ≤ cost R u ∧ cost R u ≤ C * ‖u‖ := by
  obtain ⟨v, hv, hb⟩ := lift
  refine ⟨le_csInf ⟨‖v‖, v, hv, rfl⟩ ?_, (cost_le R hv).trans hb⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hw ▸ hr w

#print axioms extension_cost

-- claim: E8-t7-2@1
/-- Strict inclusion in the branch s > 1/2, given a continuous
trace annihilating test functions and an element of nonzero trace.
The trace theorem and density at and below the endpoint are separate. -/
theorem trace_obstruction (T : V →L[ℝ] W) {D : Set V}
    (hz : ∀ v ∈ D, T v = 0) (hn : ∃ v, T v ≠ 0) :
    closure D ⊂ (univ : Set V) ∧ ¬ Dense D := by
  have h : closure D ⊆ {x | T x = 0} :=
    closure_minimal (fun _ hx => hz _ hx) (isClosed_eq T.continuous continuous_const)
  obtain ⟨v, hv⟩ := hn
  exact ⟨⟨subset_univ _, fun sub => hv (h (sub (mem_univ v)))⟩, fun d => hv (h (d v))⟩

#print axioms trace_obstruction

-- claim: E8-t7-3@1
/-- Dual part of Theorem 7.3. From the bounded identity maps between
the two normed realizations and their inverse identities, construct
mutually inverse actions on the strong duals with explicit bounds.
Equivalence of the primal Sobolev norms is an input. -/
theorem dual_identification (R : V →L[ℝ] W) (S : W →L[ℝ] V)
    (l : Function.LeftInverse S R) (r : Function.LeftInverse R S) :
    (∀ g : StrongDual ℝ W, (g.comp R).comp S = g ∧ ‖g.comp R‖ ≤ ‖g‖ * ‖R‖) ∧
    (∀ f : StrongDual ℝ V, (f.comp S).comp R = f ∧ ‖f.comp S‖ ≤ ‖f‖ * ‖S‖) := by
  constructor
  · intro g
    exact ⟨ContinuousLinearMap.ext fun w => congrArg g (r w), g.opNorm_comp_le _⟩
  · intro f
    exact ⟨ContinuousLinearMap.ext fun v => congrArg f (l v), f.opNorm_comp_le _⟩

#print axioms dual_identification

-- claim: E8-t7-5@1
/-- Equivalence of the primal and dual bounds (123)–(124) with the
same constant in the normed-space setting. Apply to the embedding
of the energy space in L^q after proving that embedding and identifying
the dual action. Does not apply to quasi-norms with q < 1. -/
theorem dual_bound (T : V →L[ℝ] W) {C : ℝ} (hc : 0 ≤ C) :
    (∀ x : V, ‖T x‖ ≤ C * ‖x‖) ↔
      (∀ g : StrongDual ℝ W, ‖g.comp T‖ ≤ C * ‖g‖) := by
  constructor
  · intro h g
    exact (g.opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left (T.opNorm_le_bound hc h) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · intro h x
    obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (T x)
    have hv := (g.comp T).le_opNorm x
    have he' : g (T x) = ‖T x‖ := by simpa using he
    rw [ContinuousLinearMap.comp_apply, he', Real.norm_eq_abs, abs_norm] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right
      ((h g).trans (mul_le_of_le_one_right hc hg)) (norm_nonneg _))

#print axioms dual_bound

-- claim: E8-t8-1@1
/-- The continuous inclusions in the J construction. R is the bounded
integral map on the representation space, and a lift of each element
of the intersection is assumed to cost at most B times its intersection
norm. Derive the two estimates in the embedding directions, including
separation from zero. Completeness of the quotient is not used here. -/
theorem interpolation_cost {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
    (R : V →L[ℝ] W) (incl : I →L[ℝ] W) {B : ℝ}
    (lift : ∀ i : I, ∃ v, R v = incl i ∧ ‖v‖ ≤ B * ‖i‖) :
    (∀ i, cost R (incl i) ≤ B * ‖i‖) ∧
    (∀ w ∈ range R, ‖w‖ ≤ (‖R‖ + 1) * cost R w) := by
  constructor
  · intro i
    obtain ⟨v,hv,hb⟩ := lift i
    exact (cost_le R hv).trans hb
  · rintro w ⟨v,hv⟩
    have hp := add_pos_of_nonneg_of_pos (norm_nonneg R) zero_lt_one
    rw [mul_comm, ← div_le_iff₀ hp]
    refine le_csInf ⟨‖v‖, v, hv, rfl⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [div_le_iff₀ hp, ← hz, mul_comm]
    exact (R.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

#print axioms interpolation_cost

end NonLocalLib.Application.E8Spaces
