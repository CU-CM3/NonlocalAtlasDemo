module

public import NonLocalLib.Application.S12InterpolationTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Uniform lower derivatives of a smooth zero extension

Theorem 4.8 asks for uniform fourth-order bounds only.
On a fixed support ball, two integrations along an axis
bound each second derivative using those fourth derivatives.
No bounds for the third derivatives are assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

def ExteriorZero (Ω : Set (ι → ℝ)) (U : Displacement ι) : Prop :=
  ∀ j x, x ∉ Ω → U j x = 0

def Outside (R : ℝ) (u : ScalarMap ι) : Prop := ∀ x, R < ‖x‖ → u x = 0

theorem Outside.partial (z : Outside R u) (i : ι) : Outside R (PD i u) := by
  intro x hx
  have c : ContinuousAt (fun t : ℝ => ‖update x i t‖) (x i) :=
    (update_deriv i x (x i)).continuousAt.norm
  have b : line i u x =ᶠ[𝓝 (x i)] fun _ => (0:ℝ) := by
    have a : R < ‖update x i (x i)‖ := by simpa using hx
    filter_upwards [c.eventually (lt_mem_nhds a)] with t ht
    exact z _ ht
  unfold PD
  rw [b.deriv_eq,deriv_const]

theorem Outside.from_derivative (z : Outside R u) (hR : 0 ≤ R)
    (p : Partial i u v) (hb : 0 ≤ B) (b : BoundedBy v B) :
    BoundedBy u (B*(2*R+1)) := by
  intro x
  by_cases e : R < ‖x‖
  · rw [z x e,abs_zero]
    positivity
  have a : R < ‖update x i (R+1)‖ := by
    apply lt_of_lt_of_le _ (coordinate_bound _ i)
    rw [update_self,abs_of_pos (by positivity)]
    linarith
  have k : |R+1-x i| ≤ 2*R+1 := by
    have c := (coordinate_bound x i).trans (le_of_not_gt e)
    rw [abs_le] at c ⊢
    constructor <;> linarith
  have r := first_error (p x) hb (fun _ => b _) k
  rw [line_self,line,z _ a,zero_sub,abs_neg] at r
  exact r

theorem Jet.compact_second (d : Jet u B) (hb : 0 ≤ B) (z : Outside R u) (hR : 0 ≤ R) :
    Order2 u (B*(2*R+1)^2) := by
  intro i j
  have a := (z.partial i).partial j
  have p := Interpolation.smooth d.smooth
  have k := (a.partial j).from_derivative hR (p.four i j j j) hb (d.fourth i j j j)
  have t := a.from_derivative hR (p.three i j j) (by positivity) k
  rw [sq,← mul_assoc]
  exact t

theorem ExteriorZero.second (z : ExteriorZero Ω U) (d : ∀ j, Jet (U j) B)
    (hb : 0 ≤ B) (hR : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) :
    ∀ j, Order2 (U j) (B*(2*R+1)^2) := by
  intro j
  apply (d j).compact_second hb _ hR
  exact fun x e => z _ _ (fun h => e.not_ge (bounded x h))

#print axioms ExteriorZero.second

end NonLocalLib.Application.S12.Interpolation
