module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Equally spaced grids enclosing a bounded open slice -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}

/-- A grid leaves at most one unit of extra room on the right. -/
structure Grid (A B : ℝ) where
  lt : A < B
  h : ℝ
  pos : 0 < h
  N : ℕ
  cover : B ≤ A + N*h
  cap : A + N*h ≤ B+1

variable (P : Grid A B)

def mesh (hab : A < B) {h : ℝ} (hh : 0 < h) (hs : h ≤ 1) : Grid A B where
  lt := hab
  h := h
  pos := hh
  N := ⌈(B-A)/h⌉₊
  cover := by
    have h₁ := (div_le_iff₀ hh).mp (Nat.le_ceil ((B-A)/h))
    linarith
  cap := by
    have h₁ := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab.le) hh.le)) hh
    rw [add_mul,div_mul_cancel₀ _ hh.ne'] at h₁
    linarith

def Grid.t (i : ℕ) := A + i * P.h
def Grid.stop := P.t P.N
def Grid.cell (i : ℕ) := Ioc (P.t i) (P.t (i+1))

@[simp] theorem Grid.zero : P.t 0 = A := by simp [Grid.t]
theorem Grid.succ (i : ℕ) : P.t (i+1) = P.t i + P.h := by simp [Grid.t]; ring
theorem Grid.strict : StrictMono P.t := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) P.pos) _

theorem Grid.left (i : ℕ) : A ≤ P.t i := P.zero.symm.trans_le (P.strict.monotone (Nat.zero_le i))
theorem Grid.right : B ≤ P.stop := P.cover
theorem Grid.end_le : P.stop ≤ B+1 := P.cap
theorem Grid.bounded (i : ℕ) (hi : i < P.N) : P.t (i+1) ≤ P.stop :=
  P.strict.monotone hi

theorem Grid.separate {i j : ℕ} (h : i ≠ j) : Disjoint (P.cell i) (P.cell j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne h with h|h
  · exact (not_lt_of_ge (hx.2.trans (P.strict.monotone h))) hy.1
  · exact (not_lt_of_ge (hy.2.trans (P.strict.monotone h))) hx.1

theorem Grid.in_box {i : ℕ} (hi : i < P.N) {x : ℝ} (hx : x ∈ P.cell i) :
    x ∈ Ioc A P.stop :=
  ⟨(P.left i).trans_lt hx.1,hx.2.trans (P.bounded i hi)⟩

#print axioms mesh
#print axioms Grid.strict
#print axioms Grid.separate
#print axioms Grid.in_box
end NonLocalLib.Kernel.SliceLimit
