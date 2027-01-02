module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Contracting
public import NonLocalLib.Kernel.MintyStepRelaxation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Implicit steps preserve the admissible set and the velocity bound
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MintyStep

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {K : ℝ} {S : Set X} {x y : X}

variable {h : ℝ} {L : ℝ≥0}

def Stable (F : X → X) (S : Set X) :=
  ∀ h : ℝ, 0 < h → ∀ y ∈ S, ∀ x, F x + h • x = F y → x ∈ S

def Sequence (F : X → X) (h : ℝ) (q : ℕ → X) :=
  ∀ n, F (q (n+1)) + h • q (n+1) = F (q n)

omit [CompleteSpace X] in
theorem shrink (hm : Ordered F) (hh : 0 < h) (he : F x + h • x = F y) :
    ‖x‖ ≤ ‖y‖ := by
  have hi := hm y x
  rw [← he,add_sub_cancel_left,real_inner_smul_right,inner_sub_left,
    real_inner_self_eq_norm_sq] at hi
  have hb := (sub_nonneg.mp (nonneg_of_mul_nonneg_right hi hh)).trans
    (real_inner_le_norm y x)
  by_cases hx : x = 0
  · simp [hx]
  exact le_of_mul_le_mul_right (by simpa only [sq] using hb) (norm_pos_iff.mpr hx)

theorem steps (hm : Ordered F) (hl : LipschitzWith L F) (hs : Stable F S)
    (hx : x ∈ S) (hh : 0 < h) :
    ∃ q : ℕ → X, q 0 = x ∧ Sequence F h q ∧ ∀ n, q n ∈ S ∧ ‖q n‖ ≤ ‖x‖ := by
  choose R hR using resolvent hm hl hh
  let q : ℕ → X := Nat.rec x (fun _ y => R (F y))
  have he : Sequence F h q := fun n => hR (F (q n))
  refine ⟨q,rfl,he,?_⟩
  intro n
  induction n with
  | zero => exact ⟨hx,le_rfl⟩
  | succ n ih =>
    exact ⟨hs h hh _ ih.1 _ (he n),(shrink hm hh (he n)).trans ih.2⟩

end NonLocalLib.Kernel.MintyStep
