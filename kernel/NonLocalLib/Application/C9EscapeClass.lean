module

public import NonLocalLib.Application.C9ScaleIdentification
public import NonLocalLib.Application.C9EmbeddingRadial
public import NonLocalLib.Application.C10Blowup
public import NonLocalLib.Application.C9DirichletTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import NonLocalLib.Application.C9EscapeWork
public import NonLocalLib.Application.C9EscapeBump
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · The test families belong to both spaces in the paper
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

omit [NeZero n] in
theorem Smooth.scale (hf : Smooth f) (s p : ℝ) (hr : 1 ≤ r) :
    Smooth (test s p r f) := by
  have hr' := zero_lt_one.trans_le hr
  refine ⟨?_,?_,outside s p hr hf.2.2⟩
  · unfold test
    exact contDiff_const.mul (hf.1.comp (by fun_prop : ContDiff ℝ ∞ (fun x : X => r⁻¹ • x)))
  · let A := Homeomorph.smul (α := X) (isUnit_iff_ne_zero.mpr (inv_ne_zero hr'.ne')).unit
    exact (hf.2.1.comp_homeomorph A).mul_left

def Member (s p : ℝ) (f : X → ℝ) :=
  BesselRange s f (ENNReal.ofReal p) ∧ MemLp f (ENNReal.ofReal p) volume ∧
    MemLp (grad s f) (ENNReal.ofReal p) volume ∧
    ∀ x, x ∉ exterior n → f x = 0

theorem Smooth.member (hf : Smooth f) (hs : 0 < s) (hl : s < 1) (hp : 1 < p) :
    Member s p f := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ep_one hp.le⟩
  obtain ⟨z,hz,hz'⟩ := test_exists hs hl hp hf.1 hf.2.1
  have he : XS s z := subset_closure (show Test s z from ⟨f,hf.1,hf.2.1,hz,hz'⟩)
  have h : BesselRange s f (ENNReal.ofReal p) :=
    (identification (n := n) hs hl hp).1.le (show XClass s f p from ⟨z,he,hz⟩)
  refine ⟨h,(Lp.memLp z.fst).ae_eq hz,(Lp.memLp z.snd).ae_eq hz',?_⟩
  exact fun x hx => Classical.byContradiction fun h₁ => hx (hf.out x h₁)

omit [NeZero n] in
theorem Smooth.integral_work (hf : Smooth f) (g : X → ℝ) :
    work g f = ∫ x in exterior n, g x*f x := by
  rw [work,← integral_indicator (open_exterior n).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ exterior n
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,show f x = 0 by by_contra h; exact hx (hf.out x h),mul_zero]

end NonLocalLib.Application.C9.Escape
