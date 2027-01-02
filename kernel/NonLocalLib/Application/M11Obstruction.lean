module

public import NonLocalLib.Application.M11Load
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, the printed dual-load bound fails at fixed positive viscosity

With zero initial data the viscosity-weighted norm at the terminal
time is already too large. All coefficients, the domain, the kernel,
and both the interaction radius and the viscosity are fixed before
the putative constant is chosen.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Stability

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open NonLocalLib.Application.M11.Limit

variable {d : ℕ}

variable (i : Fin d)

def Violates (M : ℝ) : Prop :=
  ∃ a b, BallSolution i a ∧ BallSolution i b ∧
    a.u 0 = b.u 0 ∧ a.u 0 = 0 ∧
    Integrable (fun t => dual (ballRegion d) (a.g t-b.g t)^2) (time 1) ∧
    M * cost (ballRegion d) a b < ‖a.u 1-b.u 1‖^2

theorem violation {M : ℝ} (hM : 0 < M) : Violates i M := by
  obtain ⟨r,hr,h₁,hM'⟩ := small_radius i M
  obtain ⟨f,hs,hf⟩ := Interior.small d hr h₁
  obtain ⟨hi,hc⟩ := cost_le i f hr hs hf
  have hp := (f.large i hr hs hf).1
  have ha := ball_solution i f
  have hb := ball_solution i (vacant d)
  refine ⟨_,_,ha,hb,ha.initial.trans hb.initial.symm,ha.initial,hi,?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc hM.le)
  rw [(vacant_data i 1).1,sub_zero,mul_pow,← mul_assoc]
  change M * weight i r ^ 2 * ‖f.source‖ ^ 2 < ‖(1:ℝ) • f.source‖^2
  rw [one_smul]
  exact mul_lt_of_lt_one_left (by positivity) hM'

def Obstruction (d : ℕ) : Prop :=
    ∃ i : Fin d, i.val = 0 ∧ Normal d (chosen i) ∧ 0 < coefficient i ∧
    Nondecreasing zeroGraph ∧ zeroGraph 0 0 ∧
    (∀ r a, (∀ s b, zeroGraph s b → 0 ≤ (a-b)*(r-s)) → zeroGraph r a) ∧
    {r | ∃ a, zeroGraph r a} = univ ∧
    (∀ r a, zeroGraph r a ↔ ∀ z : ℝ, (0:ℝ) + a * (z-r) ≤ 0) ∧
    ∀ M, 0 < M → Violates i M

-- claim: M11-t3-2@2
/-- For the same positive kernel, no data-independent multiplier on
the squared V* load cost controls even the terminal L² difference. -/
theorem dual_obstruction (hd : d = 2 ∨ d = 3) :
    Obstruction d := by
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := zero_conditions
  exact ⟨j,rfl,normalized j rfl,positive_coefficient j,h₁,h₂,h₃,h₄,h₅,fun _ => violation j⟩

#print axioms dual_obstruction

end NonLocalLib.Application.M11.Stability
