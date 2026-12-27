module

public import NonLocalLib.Application.E6BayOptimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drop of the extension energy controls the midpoint power
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Mild E6StepMoment E6EulerGrid E6EulerContinuity
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}
    {P G : H} {f u v : bounded ν} {s : ℝ≥0}

theorem step_drop (S : Scheme T hm c J Z) (hh : 0 < h) (hp : T P = state hm f) :
    ‖Z h f‖^2 ≤ ‖P‖^2 ∧
    distance ν m (J h f).val f.val ≤ h*c*constant m*(‖P‖^2-‖Z h f‖^2) := by
  obtain ⟨hi,he⟩ := loss_eq hm (J h f) f
  have h₀ : 0 ≤ (∫ x, E6EulerDefect.loss m (J h f).val f.val x ∂ν) :=
    integral_nonneg (E6EulerDefect.nn hm (J h f).val f.val)
  have h₁ : (∫ x, E6EulerDefect.loss m (J h f).val f.val x ∂ν) ≤
      h*c*(‖P‖^2-‖Z h f‖^2) := by
    rw [← S.trace h hh f,← hp,inner_sub_right,S.eqn h hh f,S.eqn h hh f,
      real_inner_self_eq_norm_sq] at he
    have hx := sq_nonneg ‖Z h f-P‖
    rw [norm_sub_sq_real] at hx
    linarith only [he,h₀,mul_le_mul_of_nonneg_left hx (mul_pos hh S.positive).le]
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (h₀.trans h₁) (mul_pos hh S.positive)),?_⟩
  have h₂ := mul_le_mul_of_nonneg_left h₁ (constant_pos m).le
  rw [← integral_const_mul] at h₂
  unfold distance
  exact (integral_mono (cost_int hm (J h f) f) (hi.const_mul (constant m))
    (fun x => E6Continue.gap hm _ _)).trans (h₂.trans_eq (by ring))

theorem last_level (S : Scheme T hm c J Z) (hh : 0 < h) (f : bounded ν) (n : ℕ) :
    ∃ P, Optimal T (state hm ((J h)^[n+1] f)) P ∧
      ((n+1:ℕ):ℝ)*h*c*‖P‖^2 + storage ν m ((J h)^[n+1] f).val ≤ storage ν m f.val := by
  induction n with
  | zero =>
    refine ⟨Z h f,optimal_step S hh f,?_⟩
    simpa only [Nat.zero_add,Nat.cast_one,one_mul,Function.iterate_one] using S.discharge hh f
  | succ n ih =>
    obtain ⟨P,hP,hb⟩ := ih
    let v := (J h)^[n+1] f
    rw [Function.iterate_succ_apply']
    refine ⟨Z h v,optimal_step S hh v,?_⟩
    have hu := (step_drop S hh hP.trace).1
    have hc := S.positive
    have ha := mul_le_mul_of_nonneg_left hu (show 0 ≤ ((n+1:ℕ):ℝ)*h*c by positivity)
    rw [Nat.cast_succ]
    unfold v
    linarith only [ha,hb,S.discharge hh ((J h)^[n+1] f)]

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
