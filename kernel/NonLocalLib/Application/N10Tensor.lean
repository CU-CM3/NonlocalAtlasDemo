module

public import NonLocalLib.Application.N10Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost model counts precomputed dyadic line transforms, applied
independently in each tensor direction. The recurrence for a line is
an explicit hypothesis and is not a claim about every eigenvector matrix. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N10

structure LineCost (L : ℕ → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  first : L 0 ≤ C
  split : ∀ n, L (n+1) ≤ 2 * L n + C * 2^n

lemma line {L : ℕ → ℝ} {C : ℝ} (h : LineCost L C) (n : ℕ) :
    L n ≤ C * 2^n * ((n:ℝ) + 1) := by
  induction n with
  | zero => simpa using h.first
  | succ n ih =>
    have p := mul_nonneg h.pos (show 0 ≤ (2:ℝ)^n from by positivity)
    refine (h.split n).trans ?_
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,p]

def operations (n d : ℕ) (L : ℕ → ℝ) (C : ℝ) :=
  2 * (d:ℝ) * ((2:ℝ)^n)^(d-1) * L n + C * ((2:ℝ)^n)^d

lemma tensor_cost {d : ℕ} {L : ℕ → ℝ} {C : ℝ}
    (hd : 1 ≤ d) (h : LineCost L C) (n : ℕ) :
    operations n d L C ≤ (2*(d:ℝ)+1) * C * ((2:ℝ)^n)^d * ((n:ℝ)+1) := by
  have pp := h.pos
  have dim : ((2:ℝ)^n)^(d-1)*2^n = ((2:ℝ)^n)^d := by
    rw [← pow_succ,Nat.sub_add_cancel hd]
  unfold operations
  refine (add_le_add (mul_le_mul_of_nonneg_left (line h n)
    (show 0 ≤ 2 * (d:ℝ) * ((2:ℝ)^n)^(d-1) from by positivity)) (le_refl (C * ((2:ℝ)^n)^d))).trans ?_
  have bound : 0 ≤ C * ((2:ℝ)^n)^d * (n:ℝ) := by positivity
  calc
    _ = 2 * (d:ℝ) * C * (((2:ℝ)^n)^(d-1)*2^n) * ((n:ℝ)+1) + C * ((2:ℝ)^n)^d := by ring
    _ ≤ _ := by rw [dim]; linarith only [bound]

end NonLocalLib.Application.N10
