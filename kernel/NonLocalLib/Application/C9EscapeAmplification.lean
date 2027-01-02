module

public import NonLocalLib.Application.C9ScaleIdentification
public import NonLocalLib.Application.C9EmbeddingRadial
public import NonLocalLib.Application.C10Blowup
public import NonLocalLib.Application.C9DirichletTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import NonLocalLib.Application.C9EscapeClass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · A fixed output cost with arbitrarily large positive work
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Escape

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Compact (Khomogeneous)
open scoped ContDiff
open Scale

variable {n : ℕ} {s p q a b r : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ}

open Dirichlet Rotation

variable [NeZero n]

def cost (s p : ℝ) (v : X → ℝ) := ∫ x, ‖grad s v x‖^p

def Amplifies (s p : ℝ) (g : X → ℝ) :=
  ∃ B : ℝ, ∀ A : ℝ, ∃ v : X → ℝ, Smooth v ∧ Member s p v ∧ cost s p v = B ∧
    A < ∫ x in exterior n, g x*v x

theorem amplification (hs : 0 < s) (hl : s < 1) (hp : p.HolderConjugate q) :
    Amplifies s p (load (n := n) s q) := by
  obtain ⟨f,hf,hg⟩ := base (n := n) s q
  refine ⟨cost s p f,?_⟩
  intro A
  have ht : Tendsto (fun r : ℝ => r^(s/2) * work (load s q) f) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hs)).atTop_mul_const hg
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually (eventually_gt_atTop A))).exists
  have hv := hf.scale s p hr
  refine ⟨_,hv,hv.member hs hl (exp_gt hp),power s (exp_gt hp) (zero_lt_one.trans_le hr) f,?_⟩
  rw [← hv.integral_work,grows s hp hr hf.out]
  exact he

#print axioms amplification

end NonLocalLib.Application.C9.Escape
