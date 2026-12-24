module

public import NonLocalLib.Application.S12InterpolationOther
public import NonLocalLib.Application.S12InterpolationSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Directional bounds and mixed derivatives

Constants do not depend on coordinate step ratios. Bounds
on a derivative family of order k are expressed by a single
majorant for all ordered k-tuples of coordinate directions.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

variable {B : ℝ} {u₁ u₂ u₃ u₄ : ScalarMap ι}

def BoundedBy (u : ScalarMap ι) (B : ℝ) : Prop := ∀ x, |u x| ≤ B

def Order2 (u : ScalarMap ι) (B : ℝ) := ∀ i j, BoundedBy (PD j (PD i u)) B
def Order3 (u : ScalarMap ι) (B : ℝ) := ∀ i, Order2 (PD i u) B
def Order4 (u : ScalarMap ι) (B : ℝ) := ∀ i, Order3 (PD i u) B

theorem control_G (hh : 0 < h i) (d : Partial i u u₁)
    (hb : 0 ≤ B) (b : BoundedBy u₁ B) : BoundedBy (G h i u) (4*B) :=
  fun x => gradient_control hh (d x) hb (fun _ => b _) (x i)

theorem estimate_V (hh : 0 < h i) (d : Partial i u u₁) (d₁ : Partial i u₁ u₂)
    (hb : 0 ≤ B) (b : BoundedBy u₂ B) :
    BoundedBy (V h i u-u) (4*B*(h i)^2) := by
  intro x
  have e := value_error hh (d x) (d₁ x) hb (fun _ => b _) (x i)
  rw [line_self] at e
  exact e

theorem estimate_G (hh : 0 < h i) (d : Partial i u u₁) (d₁ : Partial i u₁ u₂)
    (d₂ : Partial i u₂ u₃) (hb : 0 ≤ B) (b : BoundedBy u₃ B) :
    BoundedBy (G h i u-u₁) (16*B*(h i)^2) := by
  intro x
  have e := gradient_error hh (d x) (d₁ x) (d₂ x) hb (fun _ => b _) (x i)
  rw [line_self] at e
  exact e

theorem estimate_H (hh : 0 < h i) (d : Partial i u u₁) (d₁ : Partial i u₁ u₂)
    (d₂ : Partial i u₂ u₃) (d₃ : Partial i u₃ u₄) (hb : 0 ≤ B) (b : BoundedBy u₄ B) :
    BoundedBy (H h i u-u₂) (64*B*(h i)^2) := by
  intro x
  have e := second_error hh (d x) (d₁ x) (d₂ x) (d₃ x) hb (fun _ => b _) (x i)
  rw [line_self] at e
  exact e

end NonLocalLib.Application.S12.Interpolation
