module

public import NonLocalLib.Application.F4FurtherMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the viscosity lower extremal and its integrability

The two-slope formula is (3.5). The only tests used below are the
ordinary strict C² tests of Definition 2.2 with the original tail.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional
variable [NeZero n] {a b σ r C : ℝ} {u : Space n → ℝ} {x : Space n}

structure Supersolution (a b σ C r : ℝ) (u : X → ℝ) : Prop where
  data : Datum u
  nonneg : ∀ x, 0 ≤ u x
  lsc : ∀ x ∈ ball (0:X) r, LowerSemicontinuousAt u x
  lower : LowerTests (extremal a b σ) u (fun _ => C) (ball (0:X) r)

theorem weight_envelope (hs : 0 < σ) (hs' : σ < 2) :
    Envelope ({weight σ} : Set (X → ℝ)) (weight σ) := by
  refine ⟨singleton_nonempty _,weight_measurable _,weight_nonneg _,?_,?_⟩
  · have h := (bill_integral (n := n) (p := 1) hs hs' zero_lt_one).1
    have hm : Measurable (levy (weight σ) : X → ℝ) := by
      unfold levy
      exact ((measurable_norm.pow_const _).div
        ((measurable_norm.pow_const _).add measurable_const)).mul (weight_measurable _)
    refine h.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hw : 0 ≤ weight σ z := weight_nonneg _ _
    rw [levy,bill,Real.norm_of_nonneg (by positivity),mul_comm]
    apply mul_le_mul_of_nonneg_left _ hw
    split
    · rw [one_mul]
      apply div_le_self (sq_nonneg _)
      linarith [sq_nonneg ‖z‖]
    · exact (div_le_one (by positivity)).mpr (by linarith)
  · rintro k rfl
    exact ⟨weight_measurable _,fun z => by simp [weight],fun z => ⟨weight_nonneg _ _,le_rfl⟩⟩

theorem integrable_lower (hs : 0 < σ) (hs' : σ < 2)
    (hu : Datum u) (hu' : ContDiffAt ℝ 2 u x) (a b : ℝ) :
    Integrable (integrand a b σ u x) := by
  have h := (weight_envelope hs hs').integrable_member hu (quad_of_smooth hu')
    (mem_singleton (weight σ))
  have h0 : Integrable (fun _ : X => (0:ℝ)) := integrable_zero _ _ _
  refine (((h.sup h0).const_mul a).sub ((h.neg.sup h0).const_mul b)).congr
    (ae_of_all _ fun z => ?_)
  rw [integrand,← mix_mul _ _ _ (weight_nonneg _ _)]
  simp only [mix,delta_eq,Viscosity.jump,Pi.sub_apply,Pi.neg_apply,Pi.sup_apply,sub_eq_add_neg]

theorem mix_lower {v A B : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : A - B ≤ v) :
    a * A - b * B ≤ mix a b v := by
  unfold mix
  rcases le_total 0 v with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    nlinarith
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  nlinarith [mul_le_mul_of_nonneg_left hv (ha.le.trans hab)]

#print axioms integrable_lower

end NonLocalLib.Application.F4.Weak
