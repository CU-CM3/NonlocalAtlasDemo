module

public import NonLocalLib.Kernel.Convergence
public import NonLocalLib.Kernel.Variational
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · Constrained energies, signed perturbations and the horizon limit

Abstract models. The archived author manuscript informs the hypotheses
in the first and last statements. The middle one treats only the linear
case of the publication abstract. No version equivalence is inferred.
-/

@[expose] public section

open NonLocalLib.Kernel Filter Topology

noncomputable section

namespace NonLocalLib.Application.P5Gap

variable {H : Type*} [NormedAddCommGroup H]

-- claim: P5-result-3@1
/-- Model for Proposition 2.6. A quadratic energy controls the squared
pivot norm on a constraint stable under scaling. Assume compactness only
for normalized fields with vanishing energy, vanishing of the limit
energy, and exclusion of nonzero constrained rigid modes. The support
and radial kernel arguments giving those properties are outstanding. -/
theorem constrained [NormedSpace ℝ H] (V : Submodule ℝ H) (E : H → ℝ)
    (pos : ∀ v ∈ V, 0 ≤ E v) (hom : ∀ r : ℝ, ∀ v ∈ V, E (r • v) = r ^ 2 * E v)
    (compact : ∀ u : ℕ → H, (∀ n, u n ∈ V) → (∀ n, ‖u n‖ = 1) →
      Tendsto (fun n => E (u n)) atTop (𝓝 0) →
      ∃ v ∈ V, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v))
    (closed : ∀ u : ℕ → H, (∀ n, u n ∈ V) → ∀ v ∈ V, Tendsto u atTop (𝓝 v) →
      Tendsto (fun n => E (u n)) atTop (𝓝 0) → E v = 0)
    (rigid : ∀ v ∈ V, E v = 0 → v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ V, ‖v‖ ^ 2 ≤ C * E v := by
  have gap : ∃ c > 0, ∀ v ∈ V, ‖v‖ = 1 → c ≤ E v := by
    by_contra! h
    choose u hu hn he using fun n : ℕ =>
      h (1 / ((n : ℝ) + 1)) (by positivity)
    have hlim := squeeze_zero (f := fun n => E (u n))
      (fun n => pos (u n) (hu n)) (fun n => (he n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨v, hv, φ, hφ, ht⟩ := compact u hu hn hlim
    have hv0 := rigid v hv (closed _ (fun n => hu (φ n)) v hv ht (hlim.comp hφ.tendsto_atTop))
    have hnorm : ‖v‖ = 1 := tendsto_nhds_unique ht.norm (by
      simpa only [Function.comp_apply, hn] using (tendsto_const_nhds (x := (1 : ℝ))
        (f := atTop (α := ℕ))))
    simp [hv0] at hnorm
  obtain ⟨c, hc, h⟩ := gap
  refine ⟨c⁻¹, by positivity, fun v hv => ?_⟩
  by_cases hz : v = 0
  · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (pos _ (Submodule.zero_mem _))
  have hk := h _ (V.smul_mem ‖v‖⁻¹ hv) (norm_smul_inv_norm (𝕜 := ℝ) hz)
  rw [hom _ _ hv, inv_pow, inv_mul_eq_div] at hk
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) 2)).mp hk

#print axioms constrained

-- claim: P5-result-1@1
/-- Linear model of constrained well-posedness. Assume the constrained
Hilbert norm is the sum in squares of the pivot norm and a leading
energy A, together with a Poincaré estimate and an absolute pivot bound
on the signed term F. A sufficiently small perturbation then gives a
unique solution for every bounded load. The geometric estimates and the
nonlinear minimization problem are outside the model. -/
theorem signed [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [NormedAddCommGroup X] (J : H → X)
    (A F : H →L[ℝ] H →L[ℝ] ℝ) (C m t : ℝ)
    (hC : 0 ≤ C) (hm : 0 ≤ m) (ht : C * (|t| * m) < 1)
    (graph : ∀ u, ‖u‖ ^ 2 = ‖J u‖ ^ 2 + A u u)
    (poincare : ∀ u, ‖J u‖ ^ 2 ≤ C * A u u)
    (perturb : ∀ u, |F u u| ≤ m * ‖J u‖ ^ 2) (f : StrongDual ℝ H) :
    ∃! u, ∀ v, A u v + t * F u v = f v := by
  have hco : IsCoercive (A + t • F) := by
    refine ⟨(1 - C * (|t| * m)) / (1 + C), div_pos (sub_pos.mpr ht) (by positivity), ?_⟩
    intro u
    change _ ≤ A u u + t * F u u
    have h1 : ‖u‖ ^ 2 ≤ (1 + C) * A u u := by linarith [graph u, poincare u]
    have h2 : -(t * F u u) ≤ |t| * (m * (C * A u u)) := by
      apply (neg_le_abs _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((perturb u).trans (mul_le_mul_of_nonneg_left (poincare u) hm)) (abs_nonneg _)
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h3 : (1 - C * (|t| * m)) * A u u ≤ A u u + t * F u u := by linarith only [h2]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.le),
      mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 + C by positivity)]
  exact Variational.existsUnique _ hco f

#print axioms signed

-- claim: P5-result-7@1
/-- Model of the absorption and compactness argument in Theorem 5.4.
Given the energy inequality (5.5), uniform displacement control and
small |t|, obtain explicit bounds independent of the horizon. Apply an
energy compactness hypothesis, identification of cluster points, and
uniqueness to get strong convergence. The compactness theorem, passage
to Navier stresses and boundary trace identification are inputs. -/
theorem horizon (u : ℕ → H) (E : ℕ → ℝ) (C m t b : ℝ)
    (hC : 0 < C) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (ht : 4 * C * |t| * m < 1)
    (poincare : ∀ n, ‖u n‖ ^ 2 ≤ C * E n)
    (test : ∀ n, E n ≤ 4 * |t| * m * ‖u n‖ ^ 2 + b * ‖u n‖)
    (V : Set H) (navier : H → Prop) (target : H)
    (compact : ∀ M, (∀ n, E n ≤ M) → CompactAlong u V)
    (identify : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ w ∈ V,
      Tendsto (u ∘ φ) atTop (𝓝 w) → navier w)
    (unique : ∀ w ∈ V, navier w → w = target) :
    (∀ n, ‖u n‖ ≤ C * b / (1 - 4 * C * |t| * m)) ∧ Tendsto u atTop (𝓝 target) := by
  let B := C * b / (1 - 4 * C * |t| * m)
  have hu : ∀ n, ‖u n‖ ≤ B := by
    intro n
    apply Variational.norm_le_div_of_energy _ (sub_pos.mpr ht) (by positivity)
    linarith only [poincare n, mul_le_mul_of_nonneg_left (test n) hC.le]
  refine ⟨hu, ?_⟩
  have he : ∀ n, E n ≤ 4 * |t| * m * B ^ 2 + b * B := by
    intro n
    exact (test n).trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu n) 2) (by positivity))
      (mul_le_mul_of_nonneg_left (hu n) hb))
  exact (compact _ he).tendsto_of_unique target navier identify unique

#print axioms horizon

end NonLocalLib.Application.P5Gap
