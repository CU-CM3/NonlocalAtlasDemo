module

public import NonLocalLib.Kernel.TimeMatching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Aligning the isolated jump of each observation cell

A cell may have one large jump at an unknown time. Its two sides are
compared separately with the sampled endpoints. The grid can extend
past the compact horizon so its last mark need not be fixed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

def tick (h : ℝ) (i : ℕ) := (i:ℝ)*h

@[simp] theorem zero_tick (h : ℝ) : tick h 0 = 0 := by simp [tick]

theorem tick_succ (h : ℝ) (i : ℕ) : tick h (i+1) = tick h i + h := by simp [tick,add_mul]

theorem tick_mono (hh : 0 < h) : StrictMono (tick h) :=
  strictMono_nat_of_lt_succ fun i => by rw [tick_succ]; exact lt_add_of_pos_right _ hh

theorem tick_nn (hh : 0 < h) (i : ℕ) : 0 ≤ tick h i := by unfold tick; positivity

def sample (h : ℝ) (n : ℕ) (x : ℝ → E) (i : Fin (n+1)) := x (tick h i.val)

def Split (x : ℝ → E) (ε a b : ℝ) : Prop :=
  ∃ u ∈ Ioc a b,
    (∀ v ∈ Ico a u, dist (x v) (x a) ≤ ε) ∧
    (∀ v ∈ Icc u b, dist (x v) (x b) ≤ ε)

def Cells (x : ℝ → E) (ε h : ℝ) (n : ℕ) :=
  ∀ i < n, Split x ε (tick h i) (tick h (i+1))

structure Marks (x : ℝ → E) (ε h : ℝ) (n : ℕ) (s : ℕ → ℝ) : Prop where
  zero : s 0 = 0
  step : ∀ i < n, s i < s (i+1)
  bound : ∀ i ≤ n, tick h i - h ≤ s i ∧ s i ≤ tick h i
  near : ∀ i < n, ∀ v ∈ Ico (s i) (s (i+1)), dist (x v) (x (tick h i)) ≤ ε

theorem Cells.marks (hx : Cells x ε h n) (hh : 0 < h) (he : 0 < ε) :
    ∃ s, Marks x ε h n s := by
  classical
  let u (i : ℕ) := if hi : i < n then (hx i hi).choose else tick h (i+1)
  have hu (i) (hi : i < n) : u i ∈ Ioc (tick h i) (tick h (i+1)) ∧
      (∀ v ∈ Ico (tick h i) (u i), dist (x v) (x (tick h i)) ≤ ε) ∧
      (∀ v ∈ Icc (u i) (tick h (i+1)), dist (x v) (x (tick h (i+1))) ≤ ε) := by
    simp only [u,hi,↓reduceDIte]
    exact (hx i hi).choose_spec
  let s (j : ℕ) := Nat.casesOn (motive := fun _ => ℝ) j 0 u
  have hb (i) (hi : i ≤ n) : tick h i - h ≤ s i ∧ s i ≤ tick h i := by
    cases i with
    | zero => simp [s,hh.le]
    | succ i =>
      have h₁ := (hu i (by omega)).1
      exact ⟨by rw [tick_succ,add_sub_cancel_right]; exact h₁.1.le,h₁.2⟩
  refine ⟨s,rfl,fun i hi => (hb i hi.le).2.trans_lt (hu i hi).1.1,hb,?_⟩
  intro i hi v hv
  rcases le_total (tick h i) v with h₁|h₁
  · exact (hu i hi).2.1 v ⟨h₁,hv.2⟩
  cases i with
  | zero =>
    have e : v = tick h 0 := le_antisymm h₁ (by rw [zero_tick]; exact hv.1)
    simpa only [e,dist_self] using he.le
  | succ i => exact (hu i (by omega)).2.2 v ⟨hv.1,h₁⟩

#print axioms Cells.marks

end NonLocalLib.Kernel.Skorokhod
