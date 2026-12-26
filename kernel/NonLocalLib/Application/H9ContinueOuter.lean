module

public import NonLocalLib.Application.H9ContinueDirection
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Abel

/-!
# H9 · Resolvents in the bounded Galerkin case

Condition 3.1(ii) refers to the numerical radius r(A). For a
symmetric Galerkin matrix the supremum of the absolute Rayleigh
quotient equals its operator norm. The Neumann criterion gives a
two-sided inverse wherever the modulus exceeds this radius.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {k : ℕ} {α β ρ τ δ R θ s : ℝ} {z u : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E}

def hasInverse (M : Submodule ℂ (E × E)) (z : ℂ) :=
  ∃ P : E →L[ℂ] E, Resolvent (graph M) z P

/-- A total notation for the resolvent which imposes no condition
outside its domain. All uses below first verify existence. -/
def inverseAt (M : Submodule ℂ (E × E)) (z : ℂ) : E →L[ℂ] E := by
  classical
  exact if h : hasInverse M z then Classical.choose h else 0

theorem hasInverse.spec (h : hasInverse M z) :
    Resolvent (graph M) z (inverseAt M z) := by
  classical
  rw [inverseAt,dite_eq_left h]
  exact Classical.choose_spec h

theorem Resolvent.unique {P Q : E →L[ℂ] E}
    (h : Resolvent (graph M) z P) (h' : Resolvent (graph M) z Q) : P = Q := by
  apply ContinuousLinearMap.ext
  intro x
  simpa [shift_apply] using h.identity h' x

theorem inverse_eq {P : E →L[ℂ] E} (h : Resolvent (graph M) z P) : inverseAt M z = P :=
  (hasInverse.spec ⟨P,h⟩).unique h

def represents (M : Submodule ℂ (E × E)) (A : E →L[ℂ] E) :=
  ∀ x y, graph M x y ↔ y = A x

theorem represents.exterior [CompleteSpace E] (h : represents M A) (hz : ‖A‖ < ‖z‖) :
    hasInverse M z := by
  have hu := spectrum.mem_resolventSet_iff.mp (mem_resolventSet_of_norm_lt hz)
  rw [Algebra.algebraMap_eq_smul_one] at hu
  let L := z • (1:E →L[ℂ] E) - A
  have he (x : E) : L x = z • x - A x := rfl
  refine ⟨Ring.inverse L,⟨?_,?_⟩⟩
  · intro x y hy
    rw [(h x y).mp hy,← he]
    change (Ring.inverse L * L) x = x
    rw [Ring.inverse_mul_cancel L hu]
    rfl
  · intro y
    have he' : L (Ring.inverse L y) = y := by
      change (L * Ring.inverse L) y = y
      rw [Ring.mul_inverse_cancel L hu]
      rfl
    rw [he] at he'
    exact (h _ _).mpr (sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he').trans (add_comm _ _)))

section Symmetric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ (H × H)} {T : H →L[ℂ] H}

def numericalRadius (T : H →L[ℂ] H) := ⨆ x, |T.rayleighQuotient x|

theorem symmetric_exterior [CompleteSpace H] (h : represents D T)
    (hT : T.toLinearMap.IsSymmetric) (hz : numericalRadius T < ‖z‖) : hasInverse D z := by
  apply h.exterior
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  exact hz

end Symmetric

theorem safe.resolvent (h : safe k α cfl (τ^α * ρ) z) (ht : 0 < τ)
    (h₁ : ∀ w ∈ slitPlane, hasInverse M w)
    (h₂ : cfl → ∀ w : ℂ, ρ < ‖w‖ → hasInverse M w) :
    hasInverse M (fractional k τ α z) := by
  rw [fractional,symbol,← ofReal_inv]
  rcases h with h|⟨hc,h⟩
  · exact h₁ _ ((positive_power (inv_pos.mpr ht) _ _).mpr h)
  apply h₂ hc
  rw [norm_cpow_real,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
    Real.mul_rpow (inv_pos.mpr ht).le (norm_nonneg _),Real.inv_rpow ht.le,
    ← div_eq_inv_mul,lt_div_iff₀ (Real.rpow_pos_of_pos ht _),mul_comm]
  exact h

#print axioms symmetric_exterior

end NonLocalLib.Application.H9Continue
