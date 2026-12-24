module

public import NonLocalLib.Application.S12InterpolationBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Suprema of the ordered derivatives

An order-r derivative family ranges over all coordinate
r-tuples, including repetitions, and all spatial points.
For C⁴ data this lists the multi-index partials, with
possible repetitions that leave the supremum unchanged.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

def magnitudes {β : Type*} (f : β → ℝ) := Set.range (fun x => |f x|)

def supAbs {β : Type*} (f : β → ℝ) := sSup (magnitudes f)

theorem majorant {β : Type*} {f : β → ℝ} (b : BddAbove (magnitudes f)) (z : β) :
    |f z| ≤ supAbs f := le_csSup b (Set.mem_range_self z)

theorem majorant_nonneg {β : Type*} [Nonempty β] {f : β → ℝ}
    (b : BddAbove (magnitudes f)) : 0 ≤ supAbs f := by
  obtain ⟨z⟩ := ‹Nonempty β›
  exact (abs_nonneg _).trans (majorant b z)

omit [DecidableEq ι] in
theorem BoundedBy.sup {B : ℝ} (b : BoundedBy u B) : supAbs u ≤ B := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro z ⟨x,rfl⟩
  exact b x

def family2 (u : ScalarMap ι) (p : ι × ι × (ι → ℝ)) :=
  PD p.2.1 (PD p.1 u) p.2.2

def family3 (u : ScalarMap ι) (p : ι × ι × ι × (ι → ℝ)) :=
  family2 (PD p.1 u) p.2

def family4 (u : ScalarMap ι) (p : ι × ι × ι × ι × (ι → ℝ)) :=
  family3 (PD p.1 u) p.2

theorem majorant2 (b : BddAbove (magnitudes (family2 u))) :
    Order2 u (supAbs (family2 u)) :=
  fun j k x => majorant b (j,k,x)

theorem majorant3 (b : BddAbove (magnitudes (family3 u))) :
    Order3 u (supAbs (family3 u)) :=
  fun j k l x => majorant b (j,k,l,x)

theorem majorant4 (b : BddAbove (magnitudes (family4 u))) :
    Order4 u (supAbs (family4 u)) :=
  fun j k l p x => majorant b (j,k,l,p,x)

end NonLocalLib.Application.S12.Interpolation
