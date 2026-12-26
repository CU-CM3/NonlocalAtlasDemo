module

public import NonLocalLib.Application.H7ContinueMeshPDE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Equivalence with the displayed vector L1 scheme
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α τ : ℝ} {n : ℕ} {A : E →ₗ[ℝ] E} {v : ℕ → E}

/-- Equation (2.8) in vector form with zero source. Write k+1 for
the current level and i+1 for its lag. In particular the sum is
empty at the first time step. -/
def L1Equation (α τ : ℝ) (n : ℕ) (A : E →ₗ[ℝ] E) (v : ℕ → E) : Prop :=
  ∀ k < n, b α 0 • v (k+1) + τ^α • A (v (k+1)) =
    b α k • v 0 + ∑ i ∈ Finset.range k, (b α i-b α (i+1)) • v (k-i)

theorem history_reversed (α : ℝ) (v : ℕ → E) (k : ℕ) :
    (∑ i ∈ Finset.range k, (b α i-b α (i+1)) • v (k-i)) =
      ∑ i ∈ Finset.range k, (b α (k-(i+1))-b α (k-i)) • v (i+1) := by
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  have h₁ : k-1-i = k-(i+1) := by omega
  have h₂ : k-1-i+1 = k-i := by omega
  have h₃ : k-(k-1-i) = i+1 := by omega
  rw [h₂,h₃,h₁]

theorem L1Equation.scheme (s : L1Equation α τ n A v) (ha' : α < 1) :
    Scheme α (factor α τ) n A v := by
  intro k hk e
  apply (recurrence ha' τ (fun i => ⟪e,v i⟫) ⟪e,A (v (k+1))⟫ k).mpr
  have hs := s k hk
  rw [history_reversed] at hs
  simpa only [inner_add_right,real_inner_smul_right,inner_sum] using
    congrArg (fun w => ⟪e,w⟫) hs

theorem Scheme.vector_form (s : Scheme α (factor α τ) n A v) (ha' : α < 1) :
    L1Equation α τ n A v := by
  intro k hk
  rw [history_reversed]
  apply ext_inner_left ℝ
  intro e
  simp only [inner_add_right,real_inner_smul_right,inner_sum]
  exact (recurrence ha' τ (fun i => ⟪e,v i⟫) ⟪e,A (v (k+1))⟫ k).mp (s k hk e)

#print axioms L1Equation.scheme
#print axioms Scheme.vector_form

end NonLocalLib.Application.H7Continue
