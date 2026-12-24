module

public import NonLocalLib.Application.N10Tensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Assemble the whole-space Galerkin solve after preparation of a
separable basis. No cost for constructing this basis is included. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NonLocalLib.Kernel.Resolvent
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N10

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}

-- claim: N10-result-5@2
/-- Equations (9.9)–(9.10) in modes. The improper integral, not a finite
sinc rule, is used. Work counts a forward transform, one diagonal solve
and a reverse transform with a supplied line recurrence. At fixed d,
n is log₂(N)/d for N = (2ⁿ)ᵈ. -/
theorem modal_solution (hA : A.IsSymmetric) (hp : ∀ u, u ≠ 0 → 0 < ⟪A u,u⟫)
    {s c : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 ≤ c) (f : E)
    {d n : ℕ} {L : ℕ → ℝ} {C : ℝ} (hd : 1 ≤ d)
    (size : Module.finrank ℝ E = (2^n)^d) (speed : LineCost L C) :
    (∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (k : Fin (Module.finrank ℝ E) → ℝ) (u : E) (w : ℝ → E),
      (∀ i j, ⟪b i,b j⟫ = (if i = j then 1 else 0) ∧
        ⟪A (b i),b j⟫ = (if i = j then k i else 0)) ∧
      (∀ (t : ℝ) (v : E), t^2*⟪A (w t),v⟫ + ⟪w t,v⟫ = ⟪u,v⟫) ∧
      (∀ i, 0 < k i ∧ ⟪b i,u⟫ = ⟪b i,f⟫ / ((k i)^s + c) ∧
        IntegrableOn (fun t : ℝ => t^(-1-2*s) * ⟪b i,u-w t⟫) (Ioi 0) ∧
        (constant (1-s))⁻¹ * (∫ t in Ioi 0, t^(-1-2*s) * ⟪b i,u-w t⟫) +
          c * ⟪b i,u⟫ = ⟪b i,f⟫)) ∧
    operations n d L C ≤ (2*(d:ℝ)+1) * C * (Module.finrank ℝ E : ℝ) * ((n:ℝ)+1) := by
  constructor
  · have h0 : ∀ u, 0 ≤ ⟪A u,u⟫ := by
      intro u
      by_cases q : u = 0
      · simp [q]
      exact (hp u q).le
    obtain ⟨b,k,_,ortho,solve⟩ := commonBasis hA h0
    have pk (i) : 0 < k i := by
      have h := hp (b i) (b.orthonormal.ne_zero i)
      simpa only [(ortho i i).2, ↓reduceIte] using h
    let u := ∑ i, (⟪b i,f⟫ / ((k i)^s + c)) • b i
    let w := fun t : ℝ => ∑ i, (⟪b i,u⟫ / (1 + t^2*k i)) • b i
    refine ⟨b,k,u,w,ortho,fun t => (solve t u).1,?_⟩
    intro i
    have hu : ⟪b i,u⟫ = ⟪b i,f⟫ / ((k i)^s + c) :=
      b.orthonormal.inner_right_fintype _ _
    have hw (t : ℝ) : ⟪b i,u-w t⟫ = t^2*k i/(1+t^2*k i)*⟪b i,u⟫ := (solve t u).2 i
    refine ⟨pk i,hu,?_⟩
    simp_rw [hw]
    obtain ⟨a,q⟩ := mode hs (pk i) ⟪b i,u⟫
    refine ⟨a,?_⟩
    rw [q,← add_mul,hu]
    exact mul_div_cancel₀ _ (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (pk i) _) hc).ne'
  · rw [size]
    push_cast
    exact tensor_cost hd speed n

#print axioms modal_solution
end NonLocalLib.Application.N10
