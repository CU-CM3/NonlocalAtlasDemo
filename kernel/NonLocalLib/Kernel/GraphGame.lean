module

public import Mathlib.Order.FixedPoints
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Discrete comparison with a linear and an extremal term

Allow directed weights. The strict linear part propagates a maximum to
every outward neighbour even when the two extremal terms have ties.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.GraphGame
open Finset Relation

variable {V : Type*} [Fintype V] [Nonempty V]

def hi (f : V → ℝ) := univ.sup' univ_nonempty f
def lo (f : V → ℝ) := univ.inf' univ_nonempty f

theorem max_hit (f : V → ℝ) : ∃ x, hi f = f x :=
  let ⟨x, _, h⟩ := exists_mem_eq_sup' univ_nonempty f
  ⟨x, h⟩

theorem min_hit (f : V → ℝ) : ∃ x, lo f = f x :=
  let ⟨x, _, h⟩ := exists_mem_eq_inf' univ_nonempty f
  ⟨x, h⟩

theorem le_hi (f : V → ℝ) (x : V) : f x ≤ hi f := le_sup' f (mem_univ x)
theorem lo_le (f : V → ℝ) (x : V) : lo f ≤ f x := inf'_le f (mem_univ x)

theorem extreme {f g : V → ℝ} {c : ℝ} (h : ∀ y, f y ≤ g y + c) :
    hi f + lo f ≤ hi g + lo g + 2*c := by
  obtain ⟨x, hx⟩ := max_hit f
  obtain ⟨y, hy⟩ := min_hit g
  linarith only [h x, h y, hx, hy, le_hi g x, lo_le f y]

structure Rule (V : Type*) where
  w : V → V → ℝ
  a : V → ℝ
  b : V → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  pos : ∀ x, 0 < a x
  coefficient : ∀ x, 0 ≤ b x

namespace Rule

variable (r : Rule V)

def inc (u : V → ℝ) (x y : V) := r.w x y * (u y - u x)

def op (u : V → ℝ) (x : V) :=
  r.a x * ∑ y, r.inc u x y + r.b x * (hi (r.inc u x) + lo (r.inc u x))

def Reaches (O : Set V) : Prop :=
  ∀ x, ∃ y ∈ O, ReflTransGen (fun i j => 0 < r.w i j) x y

@[simp] theorem op_const (c : ℝ) (x : V) : r.op (fun _ => c) x = 0 := by
  obtain ⟨i, hi'⟩ := max_hit (r.inc (fun _ => c) x)
  obtain ⟨j, lo'⟩ := min_hit (r.inc (fun _ => c) x)
  rw [op, hi', lo']
  simp [inc]

theorem propagate {u v : V → ℝ} {x y : V}
    (hx : ∀ z, u z - v z ≤ u x - v x)
    (hop : r.op v x ≤ r.op u x) (hy : 0 < r.w x y) :
    u y - v y = u x - v x := by
  have hw (z : V) : r.inc u x z ≤ r.inc v x z :=
    mul_le_mul_of_nonneg_left (by linarith only [hx z]) (r.nonneg x z)
  by_contra hn
  have hlt : r.inc u x y < r.inc v x y :=
    mul_lt_mul_of_pos_left (by linarith only [lt_of_le_of_ne (hx y) hn]) hy
  have hs := sum_lt_sum (s := univ) (fun z _ => hw z) ⟨y, mem_univ _, hlt⟩
  have he := extreme (f := r.inc u x) (g := r.inc v x) (c := 0) (by simpa using hw)
  rw [mul_zero, add_zero] at he
  exact (not_lt_of_ge hop) (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hs (r.pos x))
    (mul_le_mul_of_nonneg_left he (r.coefficient x)))

theorem comparison {O : Set V} (con : r.Reaches O) {u v : V → ℝ}
    (hop : ∀ x ∉ O, r.op v x ≤ r.op u x) :
    ∃ y ∈ O, ∀ x, u x - v x ≤ u y - v y := by
  obtain ⟨x, hx⟩ := max_hit (fun z => u z - v z)
  obtain ⟨b, hb, path⟩ := con x
  let P := fun z => ∀ i, u i - v i ≤ u z - v z
  have hx' : P x := fun i => (le_hi _ i).trans (le_of_eq hx)
  have step {s : V} (p : ReflTransGen (fun i j => 0 < r.w i j) s b) :
      P s → ∃ y ∈ O, P y := by
    induction p using ReflTransGen.head_induction_on with
    | refl => exact fun h => ⟨b, hb, h⟩
    | @head a c e _ ih =>
      intro ha
      by_cases h : a ∈ O
      · exact ⟨a, h, ha⟩
      · have he := r.propagate ha (hop a h) e
        exact ih fun z => (ha z).trans (le_of_eq he.symm)
  exact step path hx'

theorem compare {O : Set V} (con : r.Reaches O) {u v : V → ℝ}
    (hop : ∀ x ∉ O, r.op v x ≤ r.op u x) (hO : ∀ x ∈ O, u x ≤ v x) : u ≤ v := by
  obtain ⟨y, hy, h⟩ := r.comparison con hop
  exact fun x => sub_nonpos.mp ((h x).trans (sub_nonpos.mpr (hO y hy)))

end Rule
end NonLocalLib.Kernel.GraphGame
