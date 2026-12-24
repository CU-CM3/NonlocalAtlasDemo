module

public import NonLocalLib.Application.P20Offsets
public import NonLocalLib.Application.P12Semidiscrete
public import NonLocalLib.Application.P20Energy
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P20.State.Hydro

open NonLocalLib.Application.P12.Cohesion

/-!
# P20 · Changes of volumetric potential energy

Calculate directly with the state integral. This works for bounded
measurable representatives and includes discontinuities at cell faces.
-/

structure Storage {d : ℕ} (k : Hydro d) where
  g : ℝ → ℝ
  pos : ∀ a, 0 ≤ g a
  dg : ∀ a, HasDerivAt g (k.G a) a

end NonLocalLib.Application.P20.State.Hydro

namespace NonLocalLib.Application.P20.State.Hydro.Storage

variable {d : ℕ} {k : Hydro d} (P : Storage k) {D : Set (Space d)}
    {u v : P20.Field D} {w r : Space d → Space d}

def density (w : Space d → Space d) (x : Space d) :=
  k.ω x * P.g (k.state w x)

def volumetric (D : Set (Space d)) (w : Space d → Space d) :=
  (k.ε^2)⁻¹ * (∫ x in D, P.density w x)

def potential (u : P20.Field D) (w : Space d → Space d) :=
  k.toLaw.potential u + P.volumetric D w

def energy (u v : P20.Field D) (w : Space d → Space d) :=
  ‖v‖^2 / 2 + P.potential u w

def augmented (u v : P20.Field D) (w : Space d → Space d) :=
  P.energy u v w + ‖u‖^2 / 2

theorem density_pos (w : Space d → Space d) (x : Space d) : 0 ≤ P.density w x :=
  mul_nonneg (k.unit x).1 (P.pos _)

theorem potential_pos (u : P20.Field D) (w : Space d → Space d) : 0 ≤ P.potential u w :=
  add_nonneg (k.toLaw.potential_nonneg u)
    (mul_nonneg (by positivity) (integral_nonneg (P.density_pos w)))

variable [IsFiniteMeasure (volume.restrict D)]

theorem densityInt (a : Representative u w) :
    Integrable (P.density w) (volume.restrict D) := by
  have c : Continuous P.g := continuous_iff_continuousAt.mpr
    (fun r => (P.dg r).continuousAt)
  have m : Measurable (P.density w) := k.meas.mul (c.measurable.comp (k.stateMeas a.meas))
  obtain ⟨B,h⟩ := a.bdd
  have g : ∀ z, ‖w z - (0 : Space d → Space d) z‖ ≤ B := fun z => by simpa using h z
  have e (x : Space d) : |k.state w x| ≤ 2*B*k.mass := by
    have b : Bounded (0 : Space d → Space d) := ⟨0, by simp⟩
    have d := k.state_gap a.meas measurable_zero a.bdd b g x
    simpa only [show k.state 0 x = 0 by simp [state,stretch],sub_zero] using d
  obtain ⟨M,j⟩ := (isCompact_Icc (a := -(2*B*k.mass)) (b := 2*B*k.mass)).exists_bound_of_continuousOn
    c.continuousOn
  apply Integrable.of_bound m.aestronglyMeasurable M
  refine .of_forall fun x => ?_
  rw [density,norm_mul,Real.norm_of_nonneg (k.unit _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (k.unit _).2).trans (j _ (abs_le.mp (e x)))

omit [IsFiniteMeasure (volume.restrict D)] in
theorem stateDifference (hD : MeasurableSet D) (a : Representative u w)
    (b : Representative v r) :
    Budget (volume.restrict D) (fun x => k.state w x - k.state r x)
      (k.mass*(‖u-v‖ + ‖u-v‖)) := by
  have l := k.stateL2 (a.sub b).meas measurable_id ((a.sub b).all hD)
  refine l.mono (.of_forall fun x => ?_)
  rw [id,k.state_sub a b]

theorem limited_change (hD : MeasurableSet D) (a : Representative u w)
    (b : Representative v r) {M : ℝ} (hm : 0 ≤ M) (h : ∀ r, |k.G r| ≤ M) :
    |P.volumetric D w - P.volumetric D r| ≤ k.hydro D M / k.ε^2 * ‖u-v‖ := by
  have lip : LipschitzWith ⟨M,hm⟩ P.g := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun x => (P.dg x).differentiableAt)
    intro x
    change ‖deriv P.g x‖ ≤ M
    rw [(P.dg x).deriv,Real.norm_eq_abs]
    exact h _
  have j := (Budget.constant (μ := volume.restrict D) hm).product
    (stateDifference (k := k) hD a b) (r := fun x => P.density w x - P.density r x)
  have y (x : Space d) :
      ‖P.density w x - P.density r x‖ ≤ ‖M‖ * ‖k.state w x - k.state r x‖ := by
    rw [density,density,← mul_sub,norm_mul,Real.norm_of_nonneg (k.unit _).1,
      Real.norm_of_nonneg hm]
    refine (mul_le_of_le_one_left (norm_nonneg _) (k.unit _).2).trans ?_
    simpa only [dist_eq_norm] using! lip.dist_le_mul (k.state w x) (k.state r x)
  rw [volumetric,volumetric,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (k.ε^2)⁻¹),← integral_sub (P.densityInt a) (P.densityInt b)]
  refine (mul_le_mul_of_nonneg_left (j (.of_forall y)) (by positivity :
    0 ≤ (k.ε^2)⁻¹)).trans_eq ?_
  simp only [hydro,Measure.real,Measure.restrict_apply_univ]
  ring

theorem quadratic_change (hD : MeasurableSet D) (a : Representative u w)
    (b : Representative v r) (h : ∀ z, P.g z = k.Lg/2*z^2) :
    |P.volumetric D w - P.volumetric D r| ≤
      (k.loadFactor / k.ε^2)/2 * (‖u‖+‖v‖) * ‖u-v‖ := by
  have l : Budget (volume.restrict D) (fun x => k.state w x + k.state r x)
      (k.mass * (‖u‖+‖u‖) + k.mass * (‖v‖+‖v‖)) :=
    (k.stateL2 a.meas measurable_id (a.all hD)).add
      (k.stateL2 b.meas measurable_id (b.all hD)) (.of_forall fun _ => norm_add_le _ _)
  let z := fun x => k.ω x * ((k.Lg/2) * (k.state w x + k.state r x))
  have q : 0 ≤ k.Lg/2 := div_nonneg k.lg (by norm_num)
  have f (x : Space d) : ‖z x‖ ≤ (k.Lg/2) * ‖k.state w x + k.state r x‖ := by
    unfold z
    rw [norm_mul,Real.norm_of_nonneg (k.unit x).1,norm_mul,
      Real.norm_of_nonneg q]
    exact mul_le_of_le_one_left (mul_nonneg q (norm_nonneg _)) (k.unit _).2
  have i := (l.scale q (.of_forall f)).product (stateDifference (k := k) hD a b)
    (r := fun x => P.density w x - P.density r x)
  have e (x : Space d) : P.density w x - P.density r x = z x * (k.state w x - k.state r x) := by
    rw [density,density,h,h]
    unfold z
    ring
  rw [volumetric,volumetric,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (k.ε^2)⁻¹),← integral_sub (P.densityInt a) (P.densityInt b)]
  refine (mul_le_mul_of_nonneg_left (i (.of_forall fun x => by rw [e,norm_mul]))
    (by positivity : 0 ≤ (k.ε^2)⁻¹)).trans_eq ?_
  unfold loadFactor
  ring

theorem limited (hD : MeasurableSet D) (le : k.ε ≤ 1) (a : Representative u w)
    (b : Representative v r) {M : ℝ} (hm : 0 ≤ M) (h : ∀ r, |k.G r| ≤ M) :
    P.potential u w - P.potential v r ≤
      (k.tensile D + k.hydro D M) / k.ε^2 * ‖u-v‖ := by
  have l := (le_abs_self _).trans ((k.toLaw.potentialLip hD u v).trans
    (mul_le_mul_of_nonneg_right (k.horizon le) (norm_nonneg _)))
  have z := (le_abs_self _).trans (P.limited_change hD a b hm h)
  rw [potential,potential,add_sub_add_comm,add_div,add_mul]
  exact add_le_add l z

theorem quadratic (hD : MeasurableSet D) (le : k.ε ≤ 1) (a : Representative u w)
    (b : Representative v r) (h : ∀ z, P.g z = k.Lg/2*z^2) :
    P.potential u w - P.potential v r ≤
      k.tensile D / k.ε^2 * ‖u-v‖ +
      (k.loadFactor / k.ε^2)/2 * (‖u‖+‖v‖) * ‖u-v‖ := by
  have l := (le_abs_self _).trans ((k.toLaw.potentialLip hD u v).trans
    (mul_le_mul_of_nonneg_right (k.horizon le) (norm_nonneg _)))
  rw [potential,potential,add_sub_add_comm]
  exact add_le_add l ((le_abs_self _).trans (P.quadratic_change hD a b h))

#print axioms limited
#print axioms quadratic

end NonLocalLib.Application.P20.State.Hydro.Storage
end
