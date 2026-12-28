module

public import NonLocalLib.Application.H3FifthPartition
public import NonLocalLib.Kernel.InverseContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous increasing processes with independent increments

The bounded transform exp(−X) turns increments of X into multipliers.
No stationary increments, integrability of X, or differentiability of
sample paths enter the argument.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Dependence
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {X : Ω → ℝ → ℝ}

def value (X : Ω → ℝ → ℝ) (t : ℝ) (ω : Ω) := exp (-(X ω t))

def dropValue (X : Ω → ℝ → ℝ) (s t : ℝ) (ω : Ω) :=
  1 - exp (-(X ω t - X ω s))

structure Rising (X : Ω → ℝ → ℝ) : Prop where
  marg : ∀ t, Measurable (fun ω => X ω t)
  start : ∀ ω, X ω 0 = 0
  nn : ∀ ω t, 0 ≤ X ω t
  mono : ∀ ω, Monotone (X ω)
  cont : ∀ ω, Continuous (X ω)

theorem Rising.curves (r : Rising X) : Curves (value X) where
  unit t :=
    ⟨(r.marg t).neg.exp,fun ω =>
      ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (r.nn ω t))⟩⟩
  start ω := by simp [value,r.start]
  mono ω _ _ h := exp_le_exp.mpr (neg_le_neg (r.mono ω h))
  cont ω := Real.continuous_exp.comp (r.cont ω).neg

theorem Rising.drop (r : Rising X) {s t : ℝ} (hst : s ≤ t) : UnitVal (dropValue X s t) where
  meas := measurable_const.sub (((r.marg t).sub (r.marg s)).neg.exp)
  bound ω := by
    have h := sub_nonneg.mpr (r.mono ω hst)
    exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h)),
      sub_le_self _ (exp_pos _).le⟩

omit [MeasurableSpace Ω] in
theorem drops_factor (X : Ω → ℝ → ℝ) (s t : ℝ) (ω : Ω) :
    value X s ω - value X t ω = value X s ω * dropValue X s t ω := by
  unfold value dropValue
  rw [mul_sub,mul_one,← exp_add]
  congr 2
  ring

theorem Rising.rigid (r : Rising X)
    (hi : ∀ s t : ℝ, 0 < s → s < t →
      IndepFun (fun ω => X ω s) (fun ω => X ω t - X ω s) P)
    {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, value X T ω = ∫ v, value X T v ∂P := by
  apply r.curves.constant hT
  intro s t hs ht
  have hind : IndepFun (value X s) (dropValue X s t) P :=
    (hi s t hs ht).comp
      (show Measurable (fun x : ℝ => exp (-x)) from measurable_id.neg.exp)
      (show Measurable (fun x : ℝ => 1 - exp (-x)) from
        measurable_const.sub measurable_id.neg.exp)
  exact change_bound (r.curves.unit _) (r.curves.unit _) (r.drop ht.le)
    hind (drops_factor X s t)

#print axioms Rising.rigid

end NonLocalLib.Application.H3.Dependence
