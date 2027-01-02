module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Selecting levels in a decreasing family of sets
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}


def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_small {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, step n < r :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)

theorem levels {E : Type*} {B : ℝ} (g : E → ℝ) (hg : ∀ x, 0 ≤ g x)
    (S : ℕ → Set E) (hne : ∀ n, (S n).Nonempty)
    (hb : ∀ n, ∀ x ∈ S n, g x ≤ B) :
    ∃ α : ℝ, (∀ n, ∃ x ∈ S n, g x ≤ α + step n) ∧
      ∀ δ : ℝ, 0 < δ → ∃ n, ∀ x ∈ S n, α - δ ≤ g x := by
  let D : Set ℝ := {r | ∃ n, ∀ x ∈ S n, r ≤ g x}
  have hd : D.Nonempty := ⟨0,0,fun x _ => hg x⟩
  have hu : BddAbove D := by
    refine ⟨B,?_⟩
    rintro r ⟨n,hr⟩
    obtain ⟨u,h⟩ := hne n
    exact (hr u h).trans (hb n u h)
  refine ⟨sSup D,fun n => ?_,fun δ hδ => ?_⟩
  · by_contra! h
    have hx : sSup D + step n ∈ D := ⟨n,fun x hx => (h x hx).le⟩
    exact (lt_add_of_pos_right (sSup D) (step_pos n)).not_ge (le_csSup hu hx)
  · obtain ⟨b,⟨n,h⟩,hb⟩ := exists_lt_of_lt_csSup hd (sub_lt_self _ hδ)
    exact ⟨n,fun x hx => hb.le.trans (h x hx)⟩

end NonLocalLib.Kernel.PowerMinimum
