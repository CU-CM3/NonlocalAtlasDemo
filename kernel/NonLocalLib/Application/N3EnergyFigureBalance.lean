module

public import NonLocalLib.Application.N3EnergyFigureStiffness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · From the Galerkin balances to the actual recursion

Tao, Tian and Du (2017), §5.4, with r = 1. The balance on
a cell is the signed sum of its two incident bond fluxes.
The boundary fluxes vanish. We use the actual integrated
load and stiffness here, and prove both directions of
the recursion, including the last balance.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N3.Figure

open MeasureTheory Set Filter Topology Function
open NonLocalLib.Kernel NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.ReflectedLoad
open scoped Classical

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

structure Mesh (N : ℕ) (h : ℝ) : Prop where
  pos : 0 < h
  span : (N:ℝ)*h = 1

variable {N i : ℕ} {h : ℝ} {U : ℕ → ℝ}

def wall (h : ℝ) (i : ℕ) := (i:ℝ)*h

theorem wall_succ (h : ℝ) (i : ℕ) : wall h (i+1) = wall h i + h := by
  simp [wall,add_mul]

theorem wall_mono (m : Mesh N h) : Monotone (wall h) :=
  fun _ _ hi => mul_le_mul_of_nonneg_right (by exact_mod_cast hi) m.pos.le

theorem Mesh.aligned (m : Mesh N h) (hi : i < N) :
    Aligned h (wall h i) (wall h (i+1)) := by
  have z : wall h 0 = 0 := by simp [wall]
  have o : wall h 1 = h := by simp [wall]
  have e : wall h N = 1 := m.span
  refine ⟨m.pos,Ioo_subset_Ioo ?_ ?_,?_,?_⟩
  · exact z.ge.trans (wall_mono m (Nat.zero_le i))
  · exact (wall_mono m hi).trans e.le
  · by_cases b : i = 0
    · exact Or.inl (by subst i; exact ⟨z,o⟩)
    exact Or.inr (o.ge.trans (wall_mono m (Nat.one_le_iff_ne_zero.mpr b)))
  · rcases (show i+1 ≤ N from hi).eq_or_lt with b|b
    · exact Or.inl ⟨by linarith only [wall_succ h i,congrArg (wall h) b,e],by rw [b,e]⟩
    have t := (wall_mono m (show (i+1)+1 ≤ N from b)).trans e.le
    rw [wall_succ] at t
    exact Or.inr (by linarith)

def face (N : ℕ) (h : ℝ) (U : ℕ → ℝ) (j : ℕ) :=
  if 0 < j ∧ j < N then stiffness h (wall h (j-1)) * (U (j-1) - U j) else 0

def Balance (N : ℕ) (h : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ i < N, face N h U (i+1) - face N h U i =
    ∫ x in Ioo (wall h i) (wall h (i+1)), corrected box h force x

theorem flux_iff (m : Mesh N h) :
    Balance N h U ↔ ∀ j ≤ N, face N h U j = -slope (wall h j) := by
  have integral (i : ℕ) (hi : i < N) :=
    cell_force (m.aligned hi) (wall_mono m (Nat.le_succ i))
  constructor
  · intro b j hj
    induction j with
    | zero => simp [face,wall,slope]
    | succ j ih =>
        have eq := (b j hj).trans (integral j hj)
        linarith only [eq,ih (Nat.le_of_succ_le hj)]
  intro b i hi
  rw [b (i+1) hi,b i hi.le,integral i hi]
  ring

theorem balance_iff (m : Mesh N h) :
    Balance N h U ↔ ∀ i, i+1 < N →
      U (i+1) - U i = 2*h/3*slope (wall h (i+1)) := by
  rw [flux_iff m]
  have hh := m.pos
  have eq (i : ℕ) (hi : i+1 < N) :
      face N h U (i+1) = -slope (wall h (i+1)) ↔
      U (i+1) - U i = 2*h/3*slope (wall h (i+1)) := by
    simp only [face,Nat.zero_lt_succ,hi,and_self,ite_true,Nat.add_sub_cancel,stiffness_eq hh]
    field_simp
    constructor <;> intro e <;> linarith only [e]
  constructor
  · exact fun b i hi => (eq i hi).mp (b _ hi.le)
  intro b j hj
  rcases hj.eq_or_lt with rfl|lt
  · have e : wall h j = 1 := m.span
    simp [face,e,endpoints.2]
  cases j with
  | zero => simp [face,wall,slope]
  | succ j => exact (eq j lt).mpr (b j lt)

#print axioms balance_iff

end NonLocalLib.Application.N3.Figure
