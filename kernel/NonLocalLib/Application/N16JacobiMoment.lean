module

public import NonLocalLib.Application.N16JacobiRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All even angular moments in the surface measure normalization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)

def ratio (n i : ℕ) := (Nat.factorial (2*i) : ℝ) * Gamma ((n:ℝ)/2) /
  ((4:ℝ)^i * (Nat.factorial i:ℝ) * Gamma ((n:ℝ)/2+i))

theorem ratio_base (hn : 0 < n) : ratio n 0 = 1 := by
  have hp : 0 < (n:ℝ)/2 := by positivity
  simp [ratio,div_self (Gamma_pos_of_pos hp).ne']

theorem ratio_step (hn : 0 < n) (i : ℕ) :
    ((n:ℝ)+2*i) * ratio n (i+1) = (2*i+1:ℝ) * ratio n i := by
  have ha : 0 < (n:ℝ)/2+i := by positivity
  have hg := Gamma_pos_of_pos ha
  rw [ratio,ratio,show 2*(i+1) = 2*i+1+1 by omega,Nat.factorial_succ,
    Nat.factorial_succ (2*i),Nat.factorial_succ i,Nat.cast_succ,← add_assoc,
    Gamma_add_one ha.ne',pow_succ]
  push_cast
  field_simp
  ring

theorem moment_unit (hu : ‖u‖ = 1) (i : ℕ) :
    moment i u = (σ).real univ * ratio (finrank ℝ E) i := by
  induction i with
  | zero => rw [moment_0,ratio_base finrank_pos,mul_one]
  | succ i ih =>
    have hn : 0 < (finrank ℝ E:ℝ) := Nat.cast_pos.mpr finrank_pos
    apply mul_left_cancel₀ (show (finrank ℝ E:ℝ)+2*i ≠ 0 by positivity)
    rw [← moment_recur i hu,ih,mul_left_comm (2*(i:ℝ)+1) ((σ).real univ),mul_left_comm ((finrank ℝ E:ℝ)+2*i) ((σ).real univ),
      ratio_step finrank_pos]

theorem sphere_moment (x : E) (i : ℕ) :
    moment i x = (σ).real univ * ratio (finrank ℝ E) i * (‖x‖^2)^i := by
  obtain ⟨u,hu⟩ := direction_exists E
  rw [moment_power i hu,moment_unit hu]

#print axioms sphere_moment

end NonLocalLib.Application.N16.Jacobi
