module

public import NonLocalLib.Application.N12ContinueAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N12 · Actual intersection lengths and the nearest-neighbor operator

Seleson, Du and Parks, SAND2016-7606J (25 July 2016), pp. 5–7, 9–10.
The left and right cells are intersected with the horizon before any
coefficient is simplified.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Grid

open NonLocalLib.Application.N12Algebra Real MeasureTheory Set

def length (x h r y : ℝ) :=
  volume.real (Icc (x-r*h) (x+r*h) ∩ Icc (y-h/2) (y+h/2))

theorem cell_right {h r : ℝ} (hh : 0 < h) (hr : r ∈ Ioc (1/2:ℝ) (3/2)) (x : ℝ) :
    length x h r (x+h) = (r-1/2)*h := by
  have lo := mul_lt_mul_of_pos_right hr.1 hh
  have hi := mul_le_mul_of_nonneg_right hr.2 hh.le
  have e : Icc (x-r*h) (x+r*h) ∩ Icc (x+h-h/2) (x+h+h/2) = Icc (x+h/2) (x+r*h) := by
    ext y
    simp only [mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨⟨_,h₁⟩,h₂,_⟩
      exact ⟨by linarith, h₁⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨by linarith,h₂⟩,by linarith,by linarith⟩
  rw [length,e,Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem cell_left {h r : ℝ} (hh : 0 < h) (hr : r ∈ Ioc (1/2:ℝ) (3/2)) (x : ℝ) :
    length x h r (x-h) = (r-1/2)*h := by
  have lo := mul_lt_mul_of_pos_right hr.1 hh
  have hi := mul_le_mul_of_nonneg_right hr.2 hh.le
  have e : Icc (x-r*h) (x+r*h) ∩ Icc (x-h-h/2) (x-h+h/2) = Icc (x-r*h) (x-h/2) := by
    ext y
    simp only [mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨⟨h₁,_⟩,_,h₂⟩
      exact ⟨h₁,by linarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨h₁,by linarith⟩,by linarith,by linarith⟩
  rw [length,e,Real.volume_real_Icc_of_le (by linarith)]
  ring

def operator (K h r α : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  K / normalizer (r*h) α * ((u (x+h)-u x) / h^α * length x h r (x+h) +
    (u (x-h)-u x) / h^α * length x h r (x-h))

def recovers (K h r α : ℝ) :=
  ∀ (u : ℝ → ℝ) (x : ℝ), operator K h r α u x =
    K * (u (x+h) - 2*u x + u (x-h)) / h^2

theorem reduce {h r : ℝ} (hh : 0 < h) (hr : r ∈ Ioc (1/2:ℝ) (3/2)) (K α : ℝ) :
    recovers K h r α ↔ reproduces K h r α := by
  have op (u x) : operator K h r α u x = clipped K h r α u x := by
    rw [operator,cell_right hh hr,cell_left hh hr,clipped]
    ring
  simp only [recovers,reproduces,op]

-- claim: N12-result-2@2
/-- Equations (13)–(14), Figure 2. With weights equal to the actual
intersection lengths and a nonzero elastic modulus, two small rational
intervals enclose all matching ratios for α = 0. The unique match for
α = 1 and the exclusion for α = 2 hold for all permitted mesh sizes. -/
theorem length_rule :
    ∃ a ∈ Icc (0.557:ℝ) 0.559, ∃ b ∈ Icc (1.383:ℝ) 1.385,
    ∀ (K h r : ℝ), K ≠ 0 → 0 < h → r ∈ Ioc (1/2:ℝ) (3/2) →
      (recovers K h r 0 ↔ r = a ∨ r = b) ∧
      (recovers K h r 1 ↔ r = 1) ∧ ¬ recovers K h r 2 := by
  obtain ⟨a,ha,b,hb,key⟩ := all_stencils
  refine ⟨a,ha,b,hb,?_⟩
  intro K h r hK hh hr
  simp only [reduce hh hr K]
  exact key K h r hK hh hr

def common (K h α V : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  K / (h^2 / h^α * V) *
    ((u (x+h)-u x) / h^α * V + (u (x-h)-u x) / h^α * V)

-- claim: N12-result-3@2
/-- Equation (20) and p. 10. The common positive step and nonzero weight
are arbitrary. Apply exactly one outward weight in the half-interval
normalization and one on each side in the equation. -/
theorem cancellation {h α V : ℝ} (hh : 0 < h) (ha : α < 3) (hv : V ≠ 0)
    (K : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    0 < normalizer h α ∧ h^2 / h^α * V ≠ 0 ∧
    common K h α V u x = K * (u (x+h)-2*u x+u (x-h))/h^2 := by
  have key := weightCancellation hh ha hv K u x
  refine ⟨key.1,by positivity,?_⟩
  rw [← key.2, common, balance, Real.rpow_sub hh, Real.rpow_two]
  ring

#print axioms length_rule
#print axioms cancellation

end NonLocalLib.Application.N12.Grid
