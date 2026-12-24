module

public import NonLocalLib.Kernel.Fractional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# C10 · Fractional variation from integrable jumps

Comi and Stefani, arXiv:1809.08575v5 (2019), §§2–3. Use the difference
form of the fractional gradient and divergence, with Lebesgue measure and
the constant from (2.1). The jump seminorm uses increments z = y − x.
-/

@[expose] public section

open NonLocalLib.Kernel NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Translation
open MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Dimensional constant from (2.1). -/
def normalization (n : ℕ) (s : ℝ) : ℝ :=
  2 ^ s * Real.pi ^ (-(n : ℝ) / 2) * Real.Gamma (((n : ℝ) + s + 1) / 2) /
    Real.Gamma ((1 - s) / 2)

theorem normalization_pos (n : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    0 < normalization n s := by
  unfold normalization
  exact div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
    (Real.Gamma_pos_of_pos (by linarith))

variable {n : ℕ}

def grad (s : ℝ) (f : Space n → ℝ) :=
  gradient volume (kernel (normalization n s) s) f

def div (s : ℝ) (φ : Space n → Space n) :=
  divergence volume (kernel (normalization n s) s) φ

def seminorm (s : ℝ) (f : Space n → ℝ) : ℝ :=
  ∫ p, jump s f p ∂(volume.prod volume)

/-- Values in the supremum of Definition 3.1, with a pointwise sup bound
on continuous tests. Boundedness is stated separately from the real supremum. -/
def tests (s : ℝ) (f : Space n → ℝ) : Set ℝ :=
  {a | ∃ φ : Space n → Space n, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (∀ x, ‖φ x‖ ≤ 1) ∧ a = ∫ x, f x * div s φ x}

theorem tests_nonempty (s : ℝ) (f : Space n → ℝ) : (tests s f).Nonempty :=
  ⟨_, 0, contDiff_const, by simp [HasCompactSupport], fun _ => by simp, rfl⟩

-- claim: C10-t3-18@1
/-- Theorem 3.18, (3.23)–(3.24), p. 23. A strongly measurable integrable
field with integrable fractional jumps has an L¹ gradient, a bounded
smooth-test supremum with the stated normalization, and integration by
parts for bounded Lipschitz tests. The proof uses the difference formulas
and increment coordinates. It does not identify a vector Radon measure,
derive the principal-value formulas, or prove (3.25)–(3.26) for classical BV. -/
theorem variationOfJumps [NeZero n] {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (f : Space n → ℝ) (hf : StronglyMeasurable f) (hi : Integrable f)
    (hj : Integrable (jump s f) (volume.prod volume)) :
    Integrable (grad s f) ∧ (∫ x, ‖grad s f x‖) ≤ normalization n s * seminorm s f ∧
    BddAbove (tests s f) ∧ sSup (tests s f) ≤ normalization n s * seminorm s f ∧
    ∀ (φ : Space n → Space n) (L : ℝ≥0) (B : ℝ), LipschitzWith L φ → (∀ x, ‖φ x‖ ≤ B) →
      (∫ x, f x * div s φ x) = -(∫ x, ⟪φ x, grad s f x⟫) := by
  have hc := (normalization_pos n hs hs').le
  have hb : ∀ a ∈ tests s f, a ≤ normalization n s * seminorm s f := by
    rintro a ⟨φ, hφ, hcompact, hnorm, rfl⟩
    obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcompact hφ (by simp)
    exact (le_abs_self _).trans (test_bound hc hs hs' hf hi hj hl hnorm)
  refine ⟨integrable_gradient (slope_integrable hc hs hf hj), l1_bound hc hs hf hj,
    ⟨_, hb⟩, csSup_le (tests_nonempty s f) hb, ?_⟩
  exact fun _ _ _ hl hnorm => Fractional.parts hc hs hs' hf hi hj hl hnorm

#print axioms variationOfJumps

end NonLocalLib.Application.C10
