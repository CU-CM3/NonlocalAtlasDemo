module

public import NonLocalLib.Kernel.ModeProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Finite orthogonal expansions with exact diagonal costs -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}
variable {I : Type*} [Fintype I] {U : Form H Y} {e : I → H} {q : I → ℝ}

/-- An orthogonal diagonalization of a possibly noninjective representation.
Expansion is required both ways so that no entries outside the actual
trial space are introduced. -/
structure Diagonal (U : Form H Y) (e : I → H) (q : I → ℝ) : Prop where
  ortho : Orthonormal ℝ e
  pos : ∀ i, 0 ≤ q i
  expansion : ∀ y, ∃ c : I → ℝ, U.lift y = ∑ i, c i • e i ∧
    U.cost y = ENNReal.ofReal (∑ i, q i * c i^2)
  realize : ∀ c : I → ℝ, ∃ y, U.lift y = ∑ i, c i • e i ∧
    U.cost y = ENNReal.ofReal (∑ i, q i * c i^2)

theorem Diagonal.mode (D : Diagonal U e q) (i : I) {y : Y} (hy : U.lift y = e i) :
    Mode U (q i) y := by
  refine ⟨by rw [hy,D.ortho.norm_eq_one],?_,?_⟩
  · obtain ⟨c,hc,he⟩ := D.expansion y
    have coef (j : I) : c j = ⟪e j,e i⟫ := by
      rw [← hy,hc,D.ortho.inner_right_sum c (Finset.mem_univ j)]
    rw [he,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [coef,real_inner_self_eq_norm_sq,D.ortho.norm_eq_one,one_pow,one_pow,mul_one]
    · intro j _ hj
      rw [coef,D.ortho.inner_eq_zero hj]
      ring
  · intro z
    obtain ⟨c,hc,he⟩ := D.expansion z
    rw [he,hy,real_inner_comm,hc,D.ortho.inner_right_sum c (Finset.mem_univ i)]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
      (f := fun j => q j*c j^2) (fun j _ => mul_nonneg (D.pos j) (sq_nonneg _)) (Finset.mem_univ i))

omit [Fintype I] in
theorem ortho_norm (h : Orthonormal ℝ e) (c : I → ℝ) (s : Finset I) :
    ‖∑ i ∈ s, c i • e i‖^2 = ∑ i ∈ s, c i^2 := by
  rw [← real_inner_self_eq_norm_sq,h.inner_sum c c]
  simp [sq]

def blockSpace (e : I → H) (s : Finset I) :=
  Submodule.span ℝ (range fun i : s => e i)

instance blockFinite (e : I → H) (s : Finset I) : FiniteDimensional ℝ (blockSpace e s) := by
  unfold blockSpace
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)

omit [Fintype I] in
theorem block_rank (h : Orthonormal ℝ e) (s : Finset I) :
    finrank ℝ (blockSpace e s) = s.card := by
  exact (finrank_span_eq_card (h.comp (fun i : s => i.val) Subtype.val_injective).linearIndependent).trans
    (Fintype.card_coe s)

#print axioms Diagonal.mode
#print axioms ortho_norm
#print axioms block_rank
end NonLocalLib.Kernel.VariationalSpectrum
