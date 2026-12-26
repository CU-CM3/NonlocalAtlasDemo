module

public import NonLocalLib.Application.I6Pairs
public import NonLocalLib.Application.N19Distribution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional control in the original L² space

Use the Dirichlet eigenbasis and positive spectrum of Section 2.2.
The solution map, its bound and symmetry are derived here. The basis
is data of the spectral definition of the operator. This file does not
construct the eigenfunctions of an elliptic boundary value problem.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.I6

open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Optimality
open NonLocalLib.Application.N19.Spectral
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → ℝ} {s : ℝ}

def fractional (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (f u : H) : Prop :=
  NonLocalLib.Kernel.Extension.Finite s e (coord b u) ∧
  action s e (coord b u) = coord b f

theorem coeff_ext (b : HilbertBasis ℕ ℝ H) {u v : H}
    (h : ∀ n, ⟪b n, u⟫ = ⟪b n, v⟫) : u = v := by
  apply b.repr.injective
  refine lp.ext (funext fun n => ?_)
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

theorem diagonal_inverse (b : HilbertBasis ℕ ℝ H) (d : ℕ → ℝ)
    {m : ℝ} (hm : 0 < m) (low : ∀ n, m ≤ d n) :
    ∃ S : H →L[ℝ] H, S.IsSymmetric ∧ ‖S‖ ≤ m⁻¹ ∧
      ∀ f n, ⟪b n, S f⟫ = ⟪b n, f⟫ / d n := by
  have major (f : H) (n : ℕ) :
      (⟪b n, f⟫ / d n) ^ 2 ≤ ⟪b n, f⟫ ^ 2 / m ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hm.le (low n) 2)
  have ex (f : H) : ∃ v, ∀ n, ⟪b n, v⟫ = ⟪b n, f⟫ / d n := by
    apply synth b (fun n => ⟪b n, f⟫ / d n)
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (major f)
      ((parseval b f).summable.div_const (m ^ 2))
  choose U hU using ex
  let L : H →ₗ[ℝ] H :=
    { toFun := U
      map_add' := by
        intro x y
        apply coeff_ext b
        intro n
        rw [hU, inner_add_right, inner_add_right, hU, hU, add_div]
      map_smul' := by
        intro c x
        apply coeff_ext b
        intro n
        simp only [hU, real_inner_smul_right, RingHom.id_apply, mul_div_assoc] }
  have bound (f : H) : ‖L f‖ ≤ m⁻¹ * ‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    have eq (n : ℕ) : ⟪b n, L f⟫ ^ 2 ≤ ⟪b n, f⟫ ^ 2 / m ^ 2 := by
      change ⟪b n, U f⟫ ^ 2 ≤ _
      rw [hU]
      exact major f n
    have h := (parseval b (L f)).tsum_eq.symm.trans_le
      ((parseval b (L f)).summable.tsum_le_tsum eq ((parseval b f).summable.div_const _))
    rwa [tsum_div_const, (parseval b f).tsum_eq, div_eq_mul_inv, mul_comm, ← inv_pow,
      ← mul_pow] at h
  let S := L.mkContinuous (m⁻¹) bound
  have c (f : H) (n : ℕ) : ⟪b n, S f⟫ = ⟪b n, f⟫ / d n := hU f n
  refine ⟨S, ?_, S.opNorm_le_bound (by positivity) bound, c⟩
  intro x y
  change ⟪S x, y⟫ = ⟪x, S y⟫
  rw [← b.tsum_inner_mul_inner, ← b.tsum_inner_mul_inner x (S y)]
  apply tsum_congr
  intro n
  rw [real_inner_comm (b n) (S x), real_inner_comm (b n) x, c, c]
  ring

theorem fractional_inverse (b : HilbertBasis ℕ ℝ H) (hs : s ∈ Ioo (0 : ℝ) 1)
    (pos : 0 < e 0) (first : ∀ n, e 0 ≤ e n) :
    ∃ S : H →L[ℝ] H, S.IsSymmetric ∧ ‖S‖ ≤ (e 0 ^ s)⁻¹ ∧
      ∀ f u, fractional b e s f u ↔ u = S f := by
  have he (n : ℕ) := pos.trans_le (first n)
  have low (n : ℕ) := Real.rpow_le_rpow pos.le (first n) hs.1.le
  obtain ⟨S, symm, bound, c⟩ :=
    diagonal_inverse b (fun n => e n ^ s) (Real.rpow_pos_of_pos pos s) low
  refine ⟨S, symm, bound, fun f u => ⟨fun hu => ?_, fun eq => ?_⟩⟩
  · apply coeff_ext b
    intro n
    rw [c, eq_div_iff (Real.rpow_pos_of_pos (he n) s).ne', mul_comm]
    exact congrFun hu.2 n
  · subst u
    have fin : NonLocalLib.Kernel.Extension.Finite (-s) e (coord b f) := by
      have h : Summable (fun n => (e 0 ^ s)⁻¹ * ⟪b n, f⟫ ^ 2) :=
        (parseval b f).summable.mul_left _
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h
      · exact mul_nonneg (Real.rpow_nonneg (he n).le _) (sq_nonneg _)
      · rw [Real.rpow_neg (he n).le]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.rpow_pos_of_pos pos s) (low n)) (sq_nonneg _)
    have co : coord b (S f) = NonLocalLib.Kernel.Extension.inverse s e (coord b f) :=
      funext (c f)
    rw [fractional, co]
    exact ⟨inverse_finite s he fin, inverse_action s he _⟩

-- claim: I6-t3-4@1
/-- Theorem 3.4 (p. 7). For the spectral definition (2.1)–(2.3) with
the first eigenvalue numbered zero, solve the state and adjoint in the
fractional space and minimize (1.1) over the variable a.e. L² bounds
(3.1). System asserts unique optimality of a pair and both directions
of the optimality system, including the adjoint equation. -/
theorem spectral_optimum {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) (hs : s ∈ Ioo (0 : ℝ) 1)
    (pos : 0 < e 0) (first : ∀ n, e 0 ≤ e n)
    {lo hi : Lp ℝ 2 ν} (hab : ∀ᵐ x ∂ν, lo x ≤ hi x)
    (t : Lp ℝ 2 ν) {μ : ℝ} (hμ : 0 < μ) :
    System (fractional b e s) (ContinuousLinearMap.id ℝ _) (boxOf ν lo hi) t μ := by
  obtain ⟨S, symm, _, solves⟩ := fractional_inverse b hs pos first
  exact pair_system _ (ContinuousLinearMap.id ℝ _) S solves symm (boxOf_nonempty hab) (boxOf_closed ν lo hi)
    (boxOf_convex ν lo hi) t hμ

#print axioms spectral_optimum

end NonLocalLib.Application.I6
