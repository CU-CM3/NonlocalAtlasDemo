module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N9 · Solenoidal tests

Du and Tian, Corollary 8, arXiv:1805.08261v2, pp. 11–12.
Drop the common factor i when testing for zero divergence.
The vector symbol is b(|k|) k / |k| at every nonzero mode.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N9Divergence

variable {I D : Type*} [Fintype D]

def mode (w : I → D → ℂ) (u : I → D → ℂ) (i : I) := ∑ j, w i j * u i j

/-- Vanishing against each trigonometric polynomial. No product of
infinite series is formed. -/
def vanishes (w : I → D → ℂ) (u : I → D → ℂ) :=
  ∀ s : Finset I, ∀ c : I → ℂ, ∑ i ∈ s, c i * mode w u i = 0

lemma modes (w : I → D → ℂ) (u : I → D → ℂ) :
    vanishes w u ↔ ∀ i, mode w u i = 0 := by
  constructor
  · intro h i
    simpa only [Finset.sum_singleton, one_mul] using h {i} (fun _ => 1)
  · intro h s c
    simp [h]

-- claim: N9-result-2@1
/-- Corollary 8 for trigonometric polynomial tests. A radial symbol
with positive scalar part at every nonzero mode has exactly the same
solenoidal fields as the local operator, including a free constant mode.
The kernel sign theorem and the passage from polynomial tests to all
smooth periodic tests are separate inputs to the distributional claim. -/
theorem solenoidal (k : I → D → ℂ) (u : I → D → ℂ) (b r : I → ℝ)
    (hr : ∀ i, k i ≠ 0 → 0 < r i) (hb : ∀ i, k i ≠ 0 → 0 < b i) :
    vanishes k u ↔ vanishes (fun i j => ((b i / r i : ℝ) : ℂ) * k i j) u := by
  rw [modes, modes]
  apply forall_congr'
  intro i
  by_cases hi : k i = 0
  · simp [mode, hi]
  have hn : ((b i / r i : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (hb i hi) (hr i hi)).ne'
  simp only [mode, mul_assoc, ← Finset.mul_sum, mul_eq_zero, hn, false_or]

#print axioms solenoidal

end NonLocalLib.Application.N9Divergence
