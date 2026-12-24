module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# S04 · discrete exterior elimination in the time domain

Treat a finite interval and the two infinite tails as blocks of
one quadrature update. The exterior starts at zero. No truncation
or finite-speed assumption is made. Only linearity of the update
blocks is used, so in particular no summability over past times
is needed at any finite step.
-/

@[expose] public section
noncomputable section
open Finset
namespace NonLocalLib.Application.S04.Memory

abbrev Interior (N : ℕ) := Fin N → ℝ
abbrev Exterior := Bool × ℕ → ℝ

variable {I X : Type*} [AddCommGroup I] [AddCommGroup X]
  [Module ℝ I] [Module ℝ X]

structure Blocks (I X : Type*) [AddCommGroup I] [AddCommGroup X]
    [Module ℝ I] [Module ℝ X] where
  A : I →ₗ[ℝ] I
  B : X →ₗ[ℝ] I
  C : I →ₗ[ℝ] X
  D : X →ₗ[ℝ] X

variable (b : Blocks I X) (u : ℕ → I)

def history (n : ℕ) : X :=
  ∑ j ∈ range n, (b.D ^ (n-1-j)) (b.C (u j))

theorem next (n : ℕ) :
    history b u (n+1) = b.D (history b u n) + b.C (u n) := by
  unfold history
  rw [sum_range_succ,map_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j hj
    have h : n+1-1-j = n-1-j+1 := by
      have := mem_range.mp hj
      omega
    rw [h,pow_succ']
    rfl
  · simp

def coupled (f : ℕ → I) (v : ℕ → X) : Prop :=
  v 0 = 0 ∧ ∀ n, u (n+1) = b.A (u n) + b.B (v n) + f n ∧
    v (n+1) = b.D (v n) + b.C (u n)

theorem reconstruct (f : ℕ → I) (v : ℕ → X) (h : coupled b u f v) :
    v = history b u := by
  funext n
  induction n with
  | zero => simpa [history] using h.1
  | succ n ih => rw [(h.2 n).2,ih,next]

def restricted (f : ℕ → I) : Prop :=
  ∀ n, u (n+1) = b.A (u n) +
      (∑ j ∈ range n, b.B ((b.D ^ (n-1-j)) (b.C (u j)))) + f n

-- claim: S04-result-1@1
/-- An exact discrete model of the boundary mechanism in the
abstract. A trajectory on the retained interval satisfies the
causal history equation exactly when it admits a unique solution
on the two discarded tails. This uses a linear update with zero
exterior initial data. It does not identify the paper's specific
z-transform coefficients or a continuum boundary condition. -/
theorem eliminate {N : ℕ} (blocks : Blocks (Interior N) Exterior)
    (x f : ℕ → Interior N) :
    restricted blocks x f ↔ ∃! v : ℕ → Exterior, coupled blocks x f v := by
  constructor
  · intro h
    refine ⟨history blocks x, ⟨by simp [history],fun n => ⟨?_,next blocks x n⟩⟩,?_⟩
    · rw [history,map_sum]
      exact h n
    · exact fun v hv => reconstruct blocks x f v hv
  · rintro ⟨v,h,_⟩ n
    have e := (h.2 n).1
    rw [reconstruct blocks x f v h,history,map_sum] at e
    exact e

#print axioms eliminate
end NonLocalLib.Application.S04.Memory
