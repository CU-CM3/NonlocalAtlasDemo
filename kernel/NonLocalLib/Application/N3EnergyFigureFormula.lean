module

public import NonLocalLib.Application.N3EnergyFigureBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Closed form and uniqueness up to the Neumann constant

Tao, Tian and Du (2017), §5.4, Figure 1. The first cell is
anchored at zero to match the displayed endpoints. This is
our reading of the plot. The numerical discussion does not
explicitly prescribe that additive constant for Example 3.
We retain arbitrary constants in the balance equivalence.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N3.Figure

open MeasureTheory Set Filter Topology Function
open NonLocalLib.Kernel NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.ReflectedLoad
open scoped Classical

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

variable {N i : ℕ} {h : ℝ} {U : ℕ → ℝ}

def mid (h : ℝ) (i : ℕ) := wall h i + h/2

def curve (h x : ℝ) :=
  2/3*target x - h^2/3*(x-1/2)^2 - h^2/12 + h^4/24

def height (h : ℝ) (i : ℕ) := curve h (mid h i)

theorem initial (h : ℝ) : height h 0 = 0 := by
  simp only [height,curve,mid,wall,target,Nat.cast_zero]
  ring

theorem curve_step (h x : ℝ) :
    curve h (x+h/2) - curve h (x-h/2) = 2*h/3*slope x := by
  unfold curve target slope
  ring

theorem height_step (h : ℝ) (i : ℕ) :
    height h (i+1) - height h i = 2*h/3*slope (wall h (i+1)) := by
  have e : mid h i = wall h (i+1)-h/2 := by rw [mid,wall_succ]; ring
  rw [height,height,e,mid,curve_step]

theorem all_balances (m : Mesh N h) :
    Balance N h U ↔ ∀ i < N, U i = U 0 + height h i := by
  rw [balance_iff m]
  constructor
  · intro b i hi
    induction i with
    | zero => rw [initial,add_zero]
    | succ i ih =>
        linarith only [b i hi,ih (Nat.lt_of_succ_lt hi),height_step h i]
  intro eq i hi
  rw [eq (i+1) hi,eq i (Nat.lt_of_succ_lt hi),add_sub_add_left_eq_sub,height_step]

theorem balanced (m : Mesh N h) : Balance N h (height h) :=
  (balance_iff m).mpr (fun i _ => height_step h i)

theorem anchored (m : Mesh N h) (b : Balance N h U) (start : U 0 = 0) :
    ∀ i < N, U i = height h i := by
  intro i hi
  rw [(all_balances m).mp b i hi,start,zero_add]

theorem wall_end (m : Mesh N h) : wall h N = 1 := m.span

theorem mid_mem (m : Mesh N h) (hi : i < N) : mid h i ∈ J :=
  (m.aligned hi).sub (by
    rw [mid,wall_succ]
    exact ⟨by linarith only [m.pos],by linarith only [m.pos]⟩)

#print axioms all_balances
#print axioms balanced
#print axioms anchored

end NonLocalLib.Application.N3.Figure
