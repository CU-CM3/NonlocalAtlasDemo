module

public import NonLocalLib.Kernel.SymmetricMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S10 · Independent symmetric GMLS model

The Atlas record S10-result-2@1 contains a publisher abstract for the 2021
journal version, DOI 10.1137/19M1277801. It gives no detailed reproduction
hypotheses. The related accepted manuscript, OSTI 1738919, §§5.1–5.4 and
(5.17), motivates the model below. The two versions have not been matched
at theorem level. This file is an independent calculation and supplies no
verification of the journal statement.

https://www.osti.gov/servlets/purl/1738919
Accepted manuscript SHA-256 19d7b112491d60928137640b435d3c09afad990e9602c08318d1b548e462e2d3.

The model uses strictly positive objective weights and kernel samples on
nonzero offsets. We construct a rule from the scalar trace constraint,
derive all first and second moments by symmetry, then prove unique optimality
among *all* feasible vectors by an exact identity for the objective gap.
No matrix inverse or multiplier uniqueness is needed.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S10

open NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments Quadrature

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def feature (ρ : ι → ℝ) (z : ι → κ → ℝ) (i : ι) : ℝ := ρ i * lengthSq (z i)

def denominator (W ρ : ι → ℝ) (z : ι → κ → ℝ) : ℝ :=
  ∑ i, W i * feature ρ z i ^ 2

def scale (W ρ : ι → ℝ) (z : ι → κ → ℝ) : ℝ :=
  Fintype.card κ * 2 / denominator W ρ z

def rule (W ρ : ι → ℝ) (z : ι → κ → ℝ) (i : ι) : ℝ :=
  scale W ρ z * W i * feature ρ z i

def effective (ρ ω : ι → ℝ) (i : ι) : ℝ := ω i * ρ i

/-- Twice the weighted least-squares objective. -/
def cost (W ω : ι → ℝ) : ℝ := ∑ i, ω i ^ 2 / W i

variable [DecidableEq κ] {W ρ : ι → ℝ} {z : ι → κ → ℝ}

/-- The constant increment is identically zero. These are the linear
and quadratic moments of the increment operator. -/
structure Feasible (ρ : ι → ℝ) (z : ι → κ → ℝ) (ω : ι → ℝ) : Prop where
  linear : ∀ k, eval Finset.univ (effective ρ ω) (fun i => z i k) = 0
  second : ∀ k l, eval Finset.univ (effective ρ ω) (fun i => z i k * z i l) =
    if k = l then 2 else 0

/-- Conditions on the given nodes and radial samples, independent of the
unknown rule. The symmetry is imposed on Wᵢρᵢ²|zᵢ|² before normalization. -/
structure Design (W ρ : ι → ℝ) (z : ι → κ → ℝ) : Prop where
  objective : ∀ i, 0 < W i
  kernel : ∀ i, 0 < ρ i
  offsets : ∀ i, 0 < lengthSq (z i)
  axes : AxisSymmetric (fun i => W i * feature ρ z i * ρ i) z

theorem Design.symmetric (h : Design W ρ z) :
    AxisSymmetric (effective ρ (rule W ρ z)) z := by
  have hweight (i : ι) : effective ρ (rule W ρ z) i =
      scale W ρ z * (W i * feature ρ z i * ρ i) := by
    rw [effective, rule]
    ring
  constructor
  · intro k
    obtain ⟨e, he⟩ := h.axes.reflect k
    exact ⟨e, fun i => ⟨by rw [hweight, hweight, (he i).1], (he i).2⟩⟩
  · intro k l
    obtain ⟨e, he⟩ := h.axes.exchange k l
    exact ⟨e, fun i => ⟨by rw [hweight, hweight, (he i).1], (he i).2⟩⟩

theorem Feasible.trace {ω : ι → ℝ} (h : Feasible ρ z ω) :
    eval Finset.univ ω (feature ρ z) = Fintype.card κ * (2 : ℝ) := by
  calc
    _ = ∑ k, eval Finset.univ (effective ρ ω) (fun i => z i k * z i k) := by
      simp only [eval, feature, lengthSq, sq, Finset.mul_sum, effective]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [h.second]

variable [Nonempty ι]

theorem Design.denominator_pos (h : Design W ρ z) : 0 < denominator W ρ z :=
  Finset.sum_pos (fun i _ => mul_pos (h.objective i)
    (sq_pos_of_pos (mul_pos (h.kernel i) (h.offsets i)))) Finset.univ_nonempty

theorem Design.trace (h : Design W ρ z) :
    eval Finset.univ (rule W ρ z) (feature ρ z) = Fintype.card κ * (2 : ℝ) := by
  calc
    _ = scale W ρ z * denominator W ρ z := by
      rw [eval, denominator, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [rule]; ring
    _ = _ := div_mul_cancel₀ _ h.denominator_pos.ne'

theorem Design.effectiveTrace (h : Design W ρ z) :
    eval Finset.univ (effective ρ (rule W ρ z)) (fun i => lengthSq (z i)) =
      Fintype.card κ * (2 : ℝ) := by
  refine Eq.trans ?_ h.trace
  exact Finset.sum_congr rfl fun _ _ => by rw [effective, feature, mul_assoc]

theorem Design.feasible (h : Design W ρ z) : Feasible ρ z (rule W ρ z) := by
  refine ⟨?_, h.symmetric.second h.effectiveTrace⟩
  intro k
  obtain ⟨e, he⟩ := h.symmetric.reflect k
  rw [← self_eq_neg, eval]
  conv_lhs => rw [← Equiv.sum_comp e (fun i => effective ρ (rule W ρ z) i * z i k)]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(he i).1, (he i).2 k, ite_eq_left rfl, mul_neg]

theorem Design.gap (h : Design W ρ z) {ω : ι → ℝ} (hf : Feasible ρ z ω) :
    cost W ω = cost W (rule W ρ z) + cost W (fun i => ω i - rule W ρ z i) := by
  have hz : 2 * scale W ρ z * (eval Finset.univ ω (feature ρ z) -
      eval Finset.univ (rule W ρ z) (feature ρ z)) = 0 := by
    rw [hf.trace, h.trace, sub_self, mul_zero]
  rw [← add_zero (cost W (rule W ρ z) + _), ← hz, eval, eval, ← Finset.sum_sub_distrib,
    Finset.mul_sum, cost, cost, cost, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hw := h.objective i
  simp only [rule]
  field_simp
  ring

/-- The rule is strictly positive, satisfies all moment constraints and
uniquely minimizes the weighted objective even if other feasible vectors
have negative entries. -/
theorem positiveOptimizer [Nonempty κ] (h : Design W ρ z) :
    (∀ i, 0 < rule W ρ z i) ∧ Feasible ρ z (rule W ρ z) ∧
    ∀ ω, Feasible ρ z ω →
      (cost W (rule W ρ z) ≤ cost W ω ∧ (cost W ω = cost W (rule W ρ z) → ω = rule W ρ z)) := by
  refine ⟨?_, h.feasible, ?_⟩
  · intro i
    have hs : 0 < scale W ρ z := div_pos
      (mul_pos (by exact_mod_cast Fintype.card_pos) (by norm_num)) h.denominator_pos
    exact mul_pos (mul_pos hs (h.objective i)) (mul_pos (h.kernel i) (h.offsets i))
  · intro ω hf
    have he := h.gap hf
    have hn (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ (ω i - rule W ρ z i) ^ 2 / W i :=
      div_nonneg (sq_nonneg _) (h.objective i).le
    refine ⟨by rw [he]; exact le_add_of_nonneg_right (Finset.sum_nonneg hn), ?_⟩
    intro hc
    have hz : cost W (fun i => ω i - rule W ρ z i) = 0 := by linarith only [he, hc]
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hi).resolve_right
      (h.objective i).ne'))

/-- The symmetric quasi-discrete operator. Each pair is averaged because
the full list already contains all reflected offsets. -/
def quasi (w : ι → ℝ) (z : ι → κ → ℝ) (u : (κ → ℝ) → ℝ) (x : κ → ℝ) : ℝ :=
  eval Finset.univ w (fun i => u (x + z i) + u (x - z i) - 2 * u x) / 2

theorem quadraticExact (h : Design W ρ z) (M : κ → κ → ℝ) (x : κ → ℝ) :
    quasi (effective ρ (rule W ρ z)) z (quadratic M) x = ∑ k, 2 * M k k := by
  rw [quasi, h.symmetric.quadratic_eval h.effectiveTrace, ← Finset.sum_mul]
  ring

/-- If the symmetric pair error is bounded by ε times the squared distance,
the consistency constant is the dimension. Here ε may include both a mesh
and a horizon term. -/
theorem pairError (h : Design W ρ z) [Nonempty κ]
    (M : κ → κ → ℝ) (x : κ → ℝ) (u : (κ → ℝ) → ℝ) {ε : ℝ}
    (herr : ∀ i, |(u (x + z i) + u (x - z i) - 2 * u x) -
      (quadratic M (x + z i) + quadratic M (x - z i) - 2 * quadratic M x)| ≤
        ε * lengthSq (z i)) :
    |quasi (effective ρ (rule W ρ z)) z u x - ∑ k, 2 * M k k| ≤ Fintype.card κ * ε := by
  let w := effective ρ (rule W ρ z)
  have hw (i) : 0 < w i := mul_pos ((positiveOptimizer h).1 i) (h.kernel i)
  rw [← quadraticExact h M x, quasi, quasi, ← sub_div, eval_sub, abs_div, abs_of_pos
    (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (abs_eval_le _ w _ (fun i => ε * lengthSq (z i)) (fun i _ => herr i)).trans_eq ?_
  calc
    _ = ε * eval Finset.univ w (fun i => lengthSq (z i)) := by
      rw [eval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_of_pos (hw i)]; ring
    _ = _ := by rw [show w = effective ρ (rule W ρ z) from rfl, h.effectiveTrace]; ring

/-- A second-order reconstruction defect and a fourth-order pair remainder
give a bound with separate mesh and horizon terms. Obtaining the two
pointwise hypotheses from smoothness and a concrete collocation basis is
an additional analytical step. -/
theorem twoScales [Nonempty κ] (h : Design W ρ z)
    (M : κ → κ → ℝ) (x : κ → ℝ) (u U : (κ → ℝ) → ℝ) {K B a δ : ℝ}
    (hK : 0 ≤ K) (hz : ∀ i, lengthSq (z i) ≤ δ ^ 2)
    (hrecon : ∀ i, |(U (x + z i) + U (x - z i) - 2 * U x) -
      (u (x + z i) + u (x - z i) - 2 * u x)| ≤ B * a ^ 2 * lengthSq (z i))
    (hrem : ∀ i, |(u (x + z i) + u (x - z i) - 2 * u x) -
      (quadratic M (x + z i) + quadratic M (x - z i) - 2 * quadratic M x)| ≤
        K * lengthSq (z i) ^ 2) :
    |quasi (effective ρ (rule W ρ z)) z U x - ∑ k, 2 * M k k| ≤
      Fintype.card κ * (B * a ^ 2 + K * δ ^ 2) := by
  apply pairError h M x U
  intro i
  refine (abs_sub_le _ (u (x + z i) + u (x - z i) - 2 * u x) _).trans ?_
  rw [add_mul]
  apply add_le_add (hrecon i)
  refine (hrem i).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz i) hK) (h.offsets i).le

#print axioms positiveOptimizer
#print axioms quadraticExact
#print axioms twoScales

end NonLocalLib.Application.S10
