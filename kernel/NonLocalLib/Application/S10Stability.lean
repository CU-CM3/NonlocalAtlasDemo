module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# S10 · stability by comparison of alias sums

Independent model of the comparison in the abstract. We use
the fourth and eighth power symbols of the separate preprint
arXiv:1907.12031v1 (2019), §4, with common positive cell
volume and Fourier normalization absorbed in the weight.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S10.Stability
open Real MeasureTheory

variable {d : ℕ}
abbrev Alias (d : ℕ) := Fin d → ℤ
abbrev Frequency (d : ℕ) := Fin d → ℝ

def response (ξ : Frequency d) (j : Alias d) :=
  ∏ i, sinc (ξ i / 2 + π*(j i : ℝ))^4

theorem cutoff (ξ : Frequency d) (j : Alias d) :
    response ξ j ∈ Set.Icc (0:ℝ) 1 := by
  have a (x : ℝ) : 0 ≤ sinc x ^ 4 := by positivity
  have b (x : ℝ) : sinc x ^ 4 ≤ 1 := by
    have v := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one x) 4
    rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, sq_abs,←pow_mul,one_pow] at v
    exact v
  unfold response
  refine ⟨Finset.prod_nonneg (fun i _ => a _),?_⟩
  generalize (Finset.univ : Finset (Fin d)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => a _)) (b _)).trans ih

def aliasRow (w : Frequency d → Alias d → ℝ) (p : ℕ)
    (ξ : Frequency d) (j : Alias d) := w ξ j * response ξ j ^ p

variable {w : Frequency d → Alias d → ℝ}

theorem compare (ξ : Frequency d) (hw : ∀ j, 0 ≤ w ξ j)
    (hs : Summable (aliasRow w 1 ξ)) :
    Summable (aliasRow w 2 ξ) ∧
    (∑' j, aliasRow w 2 ξ j) ≤ ∑' j, aliasRow w 1 ξ j := by
  have le (j : Alias d) : aliasRow w 2 ξ j ≤ aliasRow w 1 ξ j := by
    unfold aliasRow
    rw [pow_one,sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (cutoff ξ j).1 (cutoff ξ j).2) (hw j)
  have hg := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hw j) (sq_nonneg (response ξ j))) le hs
  exact ⟨hg,hg.tsum_le_tsum le hs⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- claim: S10-result-1@2
/-- In the Cartesian alias model, a coercive Galerkin form
with the eighth power response gives the same lower bound on
the norm of the fourth power collocation operator. Inputs are
the Galerkin bound and Fourier representations. The argument
does not construct the reconstruction on a scattered grid. -/
theorem norm_stability (μ : Measure (Frequency d)) (u Au : E)
    (c : ℝ) (hw : ∀ ξ j, 0 ≤ w ξ j)
    (hs : ∀ ξ, Summable (aliasRow w 1 ξ))
    (hi : ∀ p ∈ ({1,2} : Set ℕ), Integrable (fun ξ => ∑' j, aliasRow w p ξ j) μ)
    (galerkin : c * ‖u‖^2 ≤ ∫ ξ, ∑' j, aliasRow w 2 ξ j ∂μ)
    (collocation : (∫ ξ, ∑' j, aliasRow w 1 ξ j ∂μ) = inner ℝ u Au) :
    c*‖u‖ ≤ ‖Au‖ := by
  have h := integral_mono (hi 2 (by simp)) (hi 1 (by simp))
    (fun ξ => (compare ξ (hw ξ) (hs ξ)).2)
  rw [collocation] at h
  have b := (galerkin.trans h).trans
    ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) u Au))
  rcases (norm_nonneg u).eq_or_lt with he|hp
  · rw [←he,mul_zero]
    exact norm_nonneg _
  · apply le_of_mul_le_mul_left _ hp
    linarith only [b]

#print axioms compare
#print axioms norm_stability
end NonLocalLib.Application.S10.Stability
