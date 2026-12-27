module

public import NonLocalLib.Application.H7SideElliptic
public import NonLocalLib.Application.I6GradedControlDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic norms and translations on the physical unit interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid

abbrev Pivot := Lp ℝ 2 segment

theorem square (u : Pivot) : ‖u‖^2 = ∫ x, u x ^ 2 ∂segment := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem squared (u : Pivot) : Integrable (fun x => u x ^ 2) segment := by
  simpa only [Real.norm_eq_abs,sq_abs] using
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

theorem integrable (u : Pivot) : Integrable (fun x => u x) segment :=
  (Lp.memLp u).integrable (by norm_num)

def jump (u : Pivot) (t x : ℝ) :=
  (Ioc t 1).indicator (fun y => (u y - u (y-t))^2) x

def hop (u : Pivot) (t x : ℝ) := jump u t (x+t)

theorem jump_nn (u : Pivot) (t x : ℝ) : 0 ≤ jump u t x :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem jump_meas (u : Pivot) : Measurable (Function.uncurry (jump u)) := by
  have he : Function.uncurry (jump u) =
      {a : ℝ × ℝ | a.1 < a.2 ∧ a.2 ≤ 1}.indicator
        (fun a => (u a.2-u (a.2-a.1))^2) := by
    funext z
    simp only [Function.uncurry,jump,Set.indicator_apply,mem_Ioc,mem_ofPred_eq]
  have hm := (Lp.stronglyMeasurable u).measurable
  rw [he]
  exact ((hm.comp measurable_snd).sub
    (hm.comp (measurable_snd.sub measurable_fst))).pow_const 2 |>.indicator
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))

theorem hop_meas (u : Pivot) : Measurable (Function.uncurry (hop u)) :=
  (jump_meas u).comp (measurable_fst.prodMk (measurable_snd.add measurable_fst))

end UnitGrid

end NonLocalLib.Application.H7.OneSided
