module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Distinct
public import NonLocalLib.Application.G7Eventually
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Almost sure uniform attraction of all unlabelled values
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

variable {n : ℕ} {h : ℝ} {z : Fin n → UnitAddCircle}

structure Regular (z : Fin n → UnitAddCircle) (h : ℝ) : Prop where
  paths : anchored z h
  net : ∀ y : UnitAddCircle, ∃ i, dist (z i) y ≤ h
  unique : ∃! u, equation z h u
  close : ∀ u, equation z h u → ∀ i, |free u i-1/2| ≤ error n h

theorem regular (hn : 0 < n) (hh : 0 < h) (ht : h ≤ 1) (ha : accurate z h) :
    Regular z h := by
  have hd := dense hh ht ha
  have hc := joins z hn hh ht hd
  exact ⟨hc,label_near z hn hh ht hd,(binary z hh hc).1,
    fun _ hu => attraction z hn hh ht hd (equal_mass hh ht ha) hu⟩

variable {w : ℕ → ℝ}

theorem eventually_regular (H : Regime w) :
    ∀ᵐ x ∂iid, ∀ᶠ n in atTop,
      Function.Injective (posn (first n x)) ∧ Regular (first n x) (w n) := by
  filter_upwards [eventually_accurate H,all_fresh] with x hx hi
  filter_upwards [hx,small H,eventually_gt_atTop 0] with n ha ht hn
  refine ⟨?_,regular hn (H.positive n) ht ha⟩
  cases n with
  | zero => omega
  | succ n => exact hi n

def UniformHalf (w : ℕ → ℝ) (x : Sequence) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    Function.Injective (posn (first n x)) ∧ anchored (first n x) (w n) ∧
    (∃! u, equation (first n x) (w n) u) ∧
    ∀ u, equation (first n x) (w n) u → ∀ i, |free u i-1/2| < ε

theorem collapse (H : Regime w) : ∀ᵐ x ∂iid, UniformHalf w x := by
  filter_upwards [eventually_regular H] with x hx
  intro ε hε
  filter_upwards [hx,(error_zero H).eventually (gt_mem_nhds hε)] with n hr he
  exact ⟨hr.1,hr.2.paths,hr.2.unique,fun u hu i => lt_of_le_of_lt (hr.2.close u hu i) he⟩

end NonLocalLib.Application.G7.Endpoint
