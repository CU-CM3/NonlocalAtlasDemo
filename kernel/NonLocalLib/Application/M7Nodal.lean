module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# M7 · Nodal gap and saturation in the double-obstacle experiments

Arithmetic models for arXiv:2004.14379v2, (5.1) and Examples 1b, 1c, 2a.
The discrete balance and complementarity relations are inputs. No
computed trajectory or mesh is supplied by these arguments.
-/

@[expose] public section

noncomputable section

namespace NonLocalLib.Application.M7Nodal

/-- After mass lumping, g is the chemical potential plus the convolution,
ξ the difference between the kernel row mass and the potential coefficient. -/
def node (ξ g u : ℝ) :=
  -1 ≤ u ∧ u ≤ 1 ∧ ∃ p m : ℝ, 0 ≤ p ∧ 0 ≤ m ∧ p * (u - 1) = 0 ∧
    m * (u + 1) = 0 ∧ g = ξ * u + p - m

/-- Saturation can be decided without dividing by the gap. -/
theorem saturation {ξ g u : ℝ} (h : node ξ g u) (hξ : 0 ≤ ξ) :
    (ξ < g → u = 1) ∧ (g < -ξ → u = -1) ∧ (|g| < ξ → ξ * u = g) := by
  obtain ⟨hu, hv, p, m, hp, hm, hp', hm', hg⟩ := h
  rcases mul_eq_zero.mp hp' with h₁ | h₁ <;>
    rcases mul_eq_zero.mp hm' with h₂ | h₂ <;>
    rw [abs_lt] <;> refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩ <;> nlinarith

-- claim: M7-result-7@1
/-- Regional comparison with the same nodal load. In the band between
0.008 and the larger regional gap with cF = 0.4960, the variable-cF
node is pure while the constant-cF node remains strictly interior.
The actual experiments use different potentials and may have different
loads. No gradient or simulated transition width is inferred. -/
theorem regional (row g u v : ℝ) (h₁ : node (row - 0.4960) g u)
    (h₂ : node (row - (row - 0.008)) g v)
    (lo : 0.008 < |g|) (hi : |g| < row - 0.4960) :
    |u| < 1 ∧ |v| = 1 := by
  have hp := (abs_nonneg g).trans_lt hi
  have hu := (saturation h₁ hp.le).2.2 hi
  have hv := saturation h₂ (by linarith)
  constructor
  · have h : (row - 0.4960) * |u| < (row - 0.4960) * 1 := by
      rw [mul_one, ← abs_of_pos hp, ← abs_mul, hu, abs_of_pos hp]
      exact hi
    exact (mul_lt_mul_iff_right₀ hp).mp h
  · rcases lt_abs.mp lo with h | h
    · rw [hv.1 (by linarith), abs_one]
    · rw [hv.2.1 (by linarith), abs_neg, abs_one]

#print axioms regional

-- claim: M7-result-8@1
/-- Zero discrete gap model for Example 2a. Opposite strict signs of
the two endpoint loads force pure, opposite phases. For the affine
finite element on that edge derive the exact transition band where
the phase has magnitude less than a. This concerns one mesh edge,
without comparing the local solver or proving a continuum jump. -/
theorem edge (g₀ g₁ u₀ u₁ h a : ℝ) (n₀ : node 0 g₀ u₀) (n₁ : node 0 g₁ u₁)
    (h₀ : g₀ < 0) (h₁ : 0 < g₁) (hh : 0 < h) (ha : 0 < a) (hb : a ≤ 1) :
    u₀ = -1 ∧ u₁ = 1 ∧ (1 - a) * h / 2 < (1 + a) * h / 2 ∧
      ∀ x : ℝ, (0 ≤ x ∧ x ≤ h ∧ |(1 - x / h) * u₀ + x / h * u₁| < a) ↔
        (1 - a) * h / 2 < x ∧ x < (1 + a) * h / 2 := by
  have l := (saturation n₀ le_rfl).2.1 (by simpa using h₀)
  have r := (saturation n₁ le_rfl).1 h₁
  refine ⟨l, r, by linarith only [mul_pos ha hh], fun x => ?_⟩
  rw [l, r, abs_lt]
  field_simp
  constructor
  · rintro ⟨_, _, hx, hy⟩
    constructor <;> linarith
  · rintro ⟨hx, hy⟩
    have h := mul_le_mul_of_nonneg_right hb hh.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

#print axioms edge

end NonLocalLib.Application.M7Nodal
