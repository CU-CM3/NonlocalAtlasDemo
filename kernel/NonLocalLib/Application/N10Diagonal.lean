module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N10, the resolvent in a mass-orthonormal basis
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N10

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem solveShift {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (k : Fin n → ℝ) (hk : ∀ i, 0 ≤ k i) (hb : ∀ i, A (b i) = k i • b i)
    (t : ℝ) (u : E) :
    let w := ∑ i, (⟪b i, u⟫ / (1 + t^2 * k i)) • b i
    w + t^2 • A w = u ∧ ∀ i, ⟪b i, u - w⟫ =
      t^2 * k i / (1 + t^2 * k i) * ⟪b i, u⟫ := by
  dsimp only
  constructor
  · rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    conv_rhs => rw [← b.sum_repr u]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : 0 < 1 + t^2 * k i := by have := hk i; positivity
    rw [map_smul, hb, smul_smul, smul_smul, ← add_smul, b.repr_apply_apply]
    congr 1
    field_simp
  · intro i
    have hp : 0 < 1 + t^2 * k i := by have := hk i; positivity
    rw [inner_sub_right, b.orthonormal.inner_right_fintype]
    field_simp
    ring

#print axioms solveShift

-- claim: N10-result-5@1
/-- Survey preprint §9.1, (9.9)–(9.10). With the mass inner product on
the finite-dimensional trial space and the symmetric nonnegative stiffness
operator in that metric, construct a single basis diagonalizing both forms.
Solve all the shifted systems and identify the multiplier in the integrand.
The mapped Chebyshev realization, quadrature and FFT cost are separate. -/
theorem commonBasis (hA : A.IsSymmetric) (hp : ∀ u, 0 ≤ ⟪A u, u⟫) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
        (k : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, 0 ≤ k i) ∧
      (∀ i j, ⟪b i, b j⟫ = (if i = j then 1 else 0) ∧
        ⟪A (b i), b j⟫ = (if i = j then k i else 0)) ∧
      ∀ (t : ℝ) (u : E),
        let w := ∑ i, (⟪b i, u⟫ / (1 + t^2 * k i)) • b i
        (∀ v, t^2 * ⟪A w, v⟫ + ⟪w, v⟫ = ⟪u, v⟫) ∧
        ∀ i, ⟪b i, u - w⟫ = t^2 * k i / (1 + t^2 * k i) * ⟪b i, u⟫ := by
  let b := hA.eigenvectorBasis rfl
  let k := hA.eigenvalues rfl
  have hb : ∀ i, A (b i) = k i • b i := by
    intro i
    exact hA.apply_eigenvectorBasis rfl i
  have hk : ∀ i, 0 ≤ k i := by
    intro i
    have h := hp (b i)
    simpa only [hb, real_inner_smul_left, b.inner_eq_ite, ↓reduceIte, mul_one] using h
  refine ⟨b, k, hk, ?_, ?_⟩
  · intro i j
    refine ⟨b.inner_eq_ite i j, ?_⟩
    rw [hb, real_inner_smul_left, b.inner_eq_ite]
    split <;> simp
  · intro t u w
    obtain ⟨h, g⟩ := solveShift b k hk hb t u
    refine ⟨fun v => ?_, g⟩
    change w + t^2 • A w = u at h
    rw [add_comm, ← real_inner_smul_left, ← inner_add_left, h]

#print axioms commonBasis

end NonLocalLib.Application.N10
