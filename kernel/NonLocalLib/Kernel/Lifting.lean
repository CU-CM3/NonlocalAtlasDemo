module

public import NonLocalLib.Kernel.Variational
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exterior data and compact shifts

E is the Hilbert space of homogeneous variations. Admissible functions Y
may carry only a seminorm represented by a map D into a normed space.
Prescribing exterior values means requiring u - g to lie in the image
of E in Y. The lifting g is supplied on the entire domain.
-/

public section

open NonLocalLib.Kernel.Variational

namespace NonLocalLib.Kernel.Lifting

variable {E Y F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup Y] [NormedAddCommGroup F]

/-- Poincaré control and nonnegative cancellation yield coercivity in the
combined norm. The constant also works if the Poincaré constant is below one. -/
theorem coercive_of_cancellation (B : E →L[ℝ] E →L[ℝ] ℝ)
    (p d : E → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (norm : ∀ v, ‖v‖ ^ 2 ≤ p v + d v) (poincare : ∀ v, p v ≤ P * d v)
    (cancel : ∀ v, d v / 2 ≤ B v v) (v : E) :
    (1 / (2 * (P + 1))) * ‖v‖ ^ 2 ≤ B v v := by
  have hp : 0 < 2 * (P + 1) := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  linarith only [norm v, poincare v, mul_le_mul_of_nonneg_left (cancel v)
    (show 0 ≤ P + 1 by linarith)]

/-- A lower bound on the diagonal in terms of an energy part d and a mass
part p implies a Gårding bound, by a single completed square. -/
theorem garding (B M : E →L[ℝ] E →L[ℝ] ℝ) (p d : E → ℝ)
    (A : ℝ) (mass : ∀ v, M v v = p v ^ 2)
    (norm : ∀ v, ‖v‖ ^ 2 ≤ p v ^ 2 + d v ^ 2)
    (lower : ∀ v, d v ^ 2 / 2 - A * d v * p v ≤ B v v) (v : E) :
    1 / 4 * ‖v‖ ^ 2 - (A ^ 2 + 1 / 4) * M v v ≤ B v v := by
  rw [mass]
  linarith only [norm v, lower v, sq_nonneg (d v - 2 * A * p v)]

/-- Shift a Gårding form by its mass form. The coercive constant is
uniform over all shifts above the threshold. -/
theorem coercive_shift (B M : E →L[ℝ] E →L[ℝ] ℝ) {c γ β : ℝ}
    (hc : 0 < c) (threshold : γ ≤ β) (mass : ∀ v, 0 ≤ M v v)
    (lower : ∀ v, c * ‖v‖ ^ 2 - γ * M v v ≤ B v v) :
    IsCoercive (B + β • M) := by
  refine ⟨c, hc, fun v => ?_⟩
  change c * ‖v‖ * ‖v‖ ≤ B v v + β * M v v
  linarith only [lower v, mul_le_mul_of_nonneg_right threshold (mass v)]

variable (B : E →L[ℝ] E →L[ℝ] ℝ)

section Solvability

variable [CompleteSpace E]

theorem bijective (h : IsCoercive B) : Function.Bijective B := by
  constructor
  · intro v w vw
    exact (eq_solve B h (B w) (u := v) (fun z => by rw [vw])).trans
      (eq_solve B h (B w) (u := w) (fun _ => rfl)).symm
  · intro f
    refine ⟨solve B h f, ?_⟩
    ext v
    exact solve_apply B h f v

/-- If a compact shift makes a form coercive, uniqueness for the unshifted
homogeneous equation suffices for bijectivity. Use the Fredholm alternative
on the energy space, with K = (B + M)⁻¹ M. -/
theorem bijective_of_compact_shift (M : E →L[ℝ] E →L[ℝ] ℝ)
    (shifted : IsCoercive (B + M)) (compact : IsCompactOperator M)
    (homogeneous : ∀ v, B v = 0 → v = 0) : Function.Bijective B := by
  let S := solve (B + M) shifted
  let K := S.comp M
  have hk : IsCompactOperator K := compact.clm_comp S
  have shiftedEq (f : StrongDual ℝ E) : B (S f) + M (S f) = f := by
    ext v
    exact solve_apply _ shifted f v
  have fixed (v : E) (hv : K v = v) : v = 0 := by
    change S (M v) = v at hv
    have h := shiftedEq (M v)
    rw [hv] at h
    exact homogeneous v (add_right_cancel (h.trans (zero_add _).symm))
  have onto : Function.Surjective (fun v => v - K v) := by
    rcases hk.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with he | hr
    · obtain ⟨v, hv, hn⟩ := he.exists_hasEigenvector
      have eq := Module.End.mem_eigenspace_iff.mp hv
      rw [one_smul] at eq
      exact False.elim (hn (fixed v eq))
    · rw [spectrum.mem_resolventSet_iff, map_one, ContinuousLinearMap.isUnit_iff_bijective] at hr
      exact hr.2
  constructor
  · intro v w eq
    apply sub_eq_zero.mp
    apply homogeneous
    rw [map_sub, eq, sub_self]
  · intro f
    obtain ⟨v, hv⟩ := onto (S f)
    have ident : S (f + M v) = v := by
      rw [map_add]
      exact (sub_eq_iff_eq_add.mp hv).symm
    have step := shiftedEq (f + M v)
    rw [ident] at step
    exact ⟨v, add_right_cancel step⟩

end Solvability

variable (J : E →+ Y) (T : Y →+ StrongDual ℝ E)

/-- Solve B v = f - T g and lift by adding g. The range condition exactly
expresses equality of the exterior data in this representation. -/
theorem exterior_unique (bij : Function.Bijective B) (restrict : ∀ v, T (J v) = B v)
    (f : StrongDual ℝ E) (g : Y) :
    ∃! u : Y, u - g ∈ Set.range J ∧ T u = f := by
  obtain ⟨v, hv⟩ := bij.2 (f - T g)
  refine ⟨J v + g, ⟨⟨v, by rw [add_sub_cancel_right]⟩, ?_⟩, ?_⟩
  · rw [map_add, restrict, hv, sub_add_cancel]
  · rintro u ⟨⟨w, hw⟩, hu⟩
    have eq : w = v := bij.1 (by rw [← restrict, hw, map_sub, hu, hv])
    rw [eq] at hw
    exact sub_eq_iff_eq_add.mp hw.symm

/-- Bound the lifted solution in the energy seminorm measured by D. M only
needs to bound the functional generated by the particular extension g. -/
theorem exterior_bound (restrict : ∀ v, T (J v) = B v)
    (D : Y →+ F) (control : ∀ v, ‖D (J v)‖ ≤ ‖v‖)
    {c M : ℝ} (hc : 0 < c) (lower : ∀ v, c * ‖v‖ ^ 2 ≤ B v v)
    (f : StrongDual ℝ E) (g u : Y) (extension : ‖T g‖ ≤ M * ‖D g‖)
    (hu : u - g ∈ Set.range J) (test : T u = f) :
    ‖D u‖ ^ 2 ≤ ((1 / c) ^ 2 + (M / c + 1) ^ 2) * (‖f‖ ^ 2 + ‖D g‖ ^ 2) := by
  obtain ⟨v, hv⟩ := hu
  have eq : B v = f - T g := by rw [← restrict, hv, map_sub, test]
  have size : ‖v‖ ≤ ‖f - T g‖ / c := by
    apply norm_le_div_of_energy v hc (norm_nonneg _)
    refine (lower _).trans ?_
    rw [eq]
    exact (le_abs_self _).trans ((f - T g).le_opNorm _)
  have step : ‖D u‖ ≤ 1 / c * ‖f‖ + (M / c + 1) * ‖D g‖ := by
    calc
      _ = ‖D (J v) + D g‖ := by rw [← map_add, hv, sub_add_cancel]
      _ ≤ ‖D (J v)‖ + ‖D g‖ := norm_add_le _ _
      _ ≤ ‖f - T g‖ / c + ‖D g‖ := add_le_add_left ((control v).trans size) _
      _ ≤ (‖f‖ + M * ‖D g‖) / c + ‖D g‖ := by
        apply add_le_add_left
        exact div_le_div_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add_right extension _)) hc.le
      _ = _ := by ring
  apply (pow_le_pow_left₀ (norm_nonneg _) step 2).trans
  linarith only [sq_nonneg (1 / c * ‖D g‖ - (M / c + 1) * ‖f‖)]

end NonLocalLib.Kernel.Lifting
