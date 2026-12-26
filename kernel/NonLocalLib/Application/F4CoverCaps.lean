module

public import NonLocalLib.Application.F4CoverCostLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, small deficits in every prescribed cap

The zero-source case follows by positivity of the integral over a set
of positive measure. This avoids dividing by the datum at a contact.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

theorem density (hr : 0 < r) (hi : Integrable H) (hz : ∀ z, 0 ≤ H z)
    (hD : 0 ≤ D) (hb : (∫ z in ringAt n r, H z) ≤ D * (mass n * r^n))
    {S : Set X} (hm : MeasurableSet S) (hw : ball w (r/64) ⊆ ringAt n r)
    (hs : ∀ z ∈ ball w (r/64) \ S, D < H z) :
    mass n * r^n ≤ volume.real (ball w (r/64) ∩ S) := by
  rcases hD.eq_or_lt with h|hd
  · subst D
    rw [zero_mul] at hb
    let E := ball w (r/64) \ S
    have hE : MeasurableSet E := measurableSet_ball.diff hm
    have hsub : E ⊆ Function.support H := fun _ he => (hs _ he).ne'
    have he : vol E = 0 := by
      by_contra hne
      apply (not_lt.mpr hb)
      refine (integral_pos_iff_support_of_nonneg hz hi.integrableOn).mpr ?_
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Measure.restrict_apply hE,inter_eq_self_of_subset_left (sdiff_subset.trans hw)]
      exact pos_of_ne_zero hne
    have he' : volume.real E = 0 := by rw [measureReal_def,he,ENNReal.toReal_zero]
    have heq : E = ball w (r/64) \ (ball w (r/64) ∩ S) := by ext; simp [E]
    rw [heq,measureReal_sdiff inter_subset_left (measurableSet_ball.inter hm)
      measure_ball_ne_top,ball_mass _ (by positivity),show r/64 = (1/64:ℝ)*r by ring,mul_pow] at he'
    rw [show r/64 = (1/64:ℝ)*r by ring]
    unfold mass
    linarith [show 0 ≤ (1/64:ℝ)^n*r^n*V n from mul_nonneg (by positivity) (V_pos n).le]
  exact deficit_small hr hi hz hd hb hm hw (fun z he => (hs z he).le)

def capSet (u : X → ℝ) (x p : X) (F r : ℝ) := {z | gapAt u x p z ≤ F*r^2}

def Abundant (u : X → ℝ) (x p : X) (F r : ℝ) :=
  ∀ w : X, ‖w‖ = 3*r/4 →
    mass n * r^n ≤ volume.real (ball w (r/64) ∩ capSet u x p F r)

theorem cap_measurable (hu : Hyp a b σ u f) : MeasurableSet (capSet u x p F r) := by
  have hc : Measurable (fun z : X => u x + ⟪p,z⟫) := by fun_prop
  have ha : Measurable (fun z : X => x+z) := by fun_prop
  exact measurableSet_le (hc.sub (hu.meas.comp ha)) measurable_const

theorem cap_inside (hr : 0 < r) (hw : ‖w‖ = 3*r/4) :
    ball w (r/64) ⊆ ringAt n r := by
  intro z hz
  have h := mem_ball.mp hz
  refine ⟨mem_ball.mpr ?_,fun h' => ?_⟩
  · linarith [dist_triangle z w 0,dist_zero_right w]
  · linarith [dist_triangle w z 0,dist_comm w z,dist_zero_right w,mem_ball.mp h']

#print axioms density

end NonLocalLib.Application.F4.ABP
