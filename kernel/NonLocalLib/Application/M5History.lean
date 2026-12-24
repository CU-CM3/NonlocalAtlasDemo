module

public import NonLocalLib.Application.M5Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# M5 · Unique finite histories for the semi-implicit scheme

Bates, Brown and Han (2009), equations (8)–(9), (33)–(35), PDF pp. 2, 6–7.
https://www.math.ualberta.ca/ijnam/Volume-6-2009/No-1-09/2009-01-03.pdf
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M5
open NonLocalLib.Kernel.TimeStep Set
namespace Rectangle

variable (m : Rectangle) (D : m.State → m.State) (f : Point → ℝ)

/-- The difference equation, including the initial update at k = 0. -/
def Solves (U : m.History) : Prop :=
  U 0 = m.sample f ∧ ∀ k : Fin m.K, ∀ i,
    (U k.succ i - U k.castSucc i) / m.dt =
      D (U k.castSucc) i + U k.castSucc i - U k.castSucc i ^ 2 * U k.succ i

def advance (x : m.State) : m.State := fun i => x i + m.dt * D x i

lemma step_iff (x y : m.State) :
    Step (m.advance D) m.dt x y 0 ↔
    ∀ i, (y i - x i) / m.dt = D x i + x i - x i ^ 2 * y i := by
  unfold Step advance
  apply forall_congr'
  intro i
  rw [div_eq_iff m.dt_pos.ne', Pi.zero_apply]
  constructor <;> intro h <;> linarith only [h]

def next (x : m.State) : m.State :=
  Classical.choose (existsUnique_step (m.advance D) m.dt_pos.le x 0).exists

lemma next_step (x : m.State) : Step (m.advance D) m.dt x (m.next D x) 0 :=
  Classical.choose_spec (existsUnique_step (m.advance D) m.dt_pos.le x 0).exists

def flow (k : ℕ) : m.State := (m.next D)^[k] (m.sample f)

lemma flow_step (k : ℕ) : Step (m.advance D) m.dt (m.flow D f k) (m.flow D f (k+1)) 0 := by
  unfold flow
  rw [Function.iterate_succ_apply']
  exact m.next_step D _

def history : m.History := fun k => m.flow D f k.val

lemma history_solves : m.Solves D f (m.history D f) :=
  ⟨rfl,fun k => (m.step_iff D _ _).mp (m.flow_step D f k.val)⟩

lemma history_unique {U : m.History} (hU : m.Solves D f U) : U = m.history D f := by
  funext k
  induction k using Fin.induction with
  | zero => exact hU.1
  | succ k ih =>
    have h := (m.step_iff D _ _).mpr (hU.2 k)
    rw [ih] at h
    exact (existsUnique_step (m.advance D) m.dt_pos.le _ _).unique h (m.flow_step D f k.val)

theorem existsUnique_history : ∃! U, m.Solves D f U :=
  ⟨m.history D f,m.history_solves D f,fun _ => m.history_unique D f⟩

/-- Transfer a uniform pointwise estimate on the canonical flow to the
maximum of any solution on the finite time grid. -/
theorem max_bound {B : ℝ} (h : ∀ k : Fin (m.K+1), ∀ i, |m.flow D f k.val i| ≤ B)
    (U : m.History) (hU : m.Solves D f U) (k : Fin (m.K+1)) : m.maximum (U k) ≤ B := by
  rw [m.history_unique D f hU]
  exact m.maximum_le (h k)

#print axioms existsUnique_history
#print axioms max_bound

end Rectangle
end NonLocalLib.Application.M5
