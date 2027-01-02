module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectClass
public import NonLocalLib.Kernel.PowerMinimumStationary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Every homogeneous finite-energy graph is an admissible variation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

variable [NeZero n]


open PowerMinimum

variable {F : Space n → Space n → ℝ} {g φ : Space n → ℝ}
    {Q : Space n → Space n → Space n}


omit [NeZero n] in
theorem along_class (hs : 0 < s) {u v w : LpR n p}
    (hu : u ∈ boundary Ω hs w) (hv : zeroOff Ω (smoothOp n p hs v)) (t : ℝ) :
    u + t • v ∈ boundary Ω hs w := by
  let T := smoothOp n p hs
  change ∀ᵐ x, x ∉ Ω → T (u + t • v) x = T w x
  rw [map_add,map_smul]
  filter_upwards [hu,hv,Lp.coeFn_add (T u) (t • T v),Lp.coeFn_smul t (T v)]
    with x hx hy ha hb h
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,show T v x = 0 from hy h,smul_zero,add_zero]
  exact hx h

def spatialDerivative (F : X → X → ℝ) (Q : X → X → X) :=
  ∀ᵐ x, ∀ z, HasFDerivAt (F x) (innerSL ℝ (Q x z)) z

def solves (Ω : Set X) (s : ℝ) (Q : X → X → X) (g : X → ℝ) (z : Graph n p) :=
  ∀ v : Graph n p, XS s v → zeroOff Ω v.fst →
    Integrable (fun x => ⟪Q x (z.snd x),v.snd x⟫) ∧
    (∫ x, ⟪Q x (z.snd x),v.snd x⟫) = ∫ x in Ω, g x * v.fst x

end NonLocalLib.Application.C9.Direct
