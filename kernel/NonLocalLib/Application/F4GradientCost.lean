module

public import NonLocalLib.Application.F4GradientCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the kernel translation assumption and exterior cancellation

The hypothesis on the full kernel is precisely the tail integral
of the translated difference divided by the displacement norm. Its
integrability away from the origin follows from the envelope.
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


variable {α β A B C D E M R r d L κ a b s σ : ℝ}
  {u v f g q : Space n → ℝ} {x y z h k : Space n} {Ω : Set (Space n)}
  {K : Set (Space n → ℝ)} {W : Space n → ℝ} {I : Operator n}

variable {p : Space n → ℝ}

/-- The common constant in (13.2) or (14.2). -/
def ShiftControl (K : Set (X → ℝ)) (d L : ℝ) :=
  ∀ p ∈ K, ∀ h : X, ‖h‖ < d/2 →
    (∫ z in (ball (0:X) d)ᶜ, |p z - p (z-h)| / ‖h‖) ≤ L

def changeCost (p : X → ℝ) (d : ℝ) (h : X) (z : X) :=
  if d ≤ ‖z‖ then |p z - p (z-h)| else 0

theorem change_integrable (hen : Envelope K W) (hp : p ∈ K)
    (hd : 0 < d) (hh : ‖h‖ < d/2) :
    Integrable (changeCost p d h) := by
  have hm := (hen.kernels _ hp).1
  have hmeas : Measurable (changeCost p d h) := by
    unfold changeCost
    exact Measurable.ite (measurableSet_le measurable_const measurable_norm)
      (by fun_prop) measurable_const
  have hi := (hen.int_tail hd).fun_add ((hen.int_tail (half_pos hd)).comp_sub_right h)
  refine hi.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  unfold changeCost
  split
  next hz =>
    have hz' : d/2 ≤ ‖z-h‖ := by
      linarith [norm_sub_norm_le z h]
    have h₁ := (hen.kernels _ hp).2.2 z
    have h₂ := (hen.kernels _ hp).2.2 (z-h)
    rw [Real.norm_of_nonneg (abs_nonneg _),Viscosity.tail,Viscosity.tail,
      ite_eq_left hz,ite_eq_left hz',abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  rw [norm_zero]
  exact add_nonneg (hen.tail_nonneg _ _) (hen.tail_nonneg _ _)

theorem ShiftControl.cost (hc : ShiftControl K d L) (hp : p ∈ K) (hh : ‖h‖ < d/2) :
    (∫ z, changeCost p d h z) ≤ L*‖h‖ := by
  by_cases hz : h = 0
  · simp [hz,changeCost]
  have he : changeCost p d h =
      ((ball (0:X) d)ᶜ).indicator (fun z => |p z - p (z-h)|) := by
    ext z
    simp [changeCost,indicator]
  have hs := hc p hp h hh
  rw [he,integral_indicator measurableSet_ball.compl]
  rw [integral_div] at hs
  exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mp hs

theorem far_term_integrable (hen : Envelope K W) (hp : p ∈ K)
    (hd : 0 < d) (hm : Measurable f) (hb : ∀ z, |f z| ≤ B)
    (hz : ∀ z, ‖z‖ < d → f z = 0) :
    Integrable (fun z => p z * f z) := by
  refine ((hen.int_tail hd).mul_const B).mono'
    ((hen.kernels _ hp).1.mul hm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hk := (hen.kernels _ hp).2.2 z
  rw [norm_mul,Real.norm_of_nonneg hk.1,Real.norm_eq_abs,Viscosity.tail]
  split
  next h => exact mul_le_mul hk.2 (hb z) (abs_nonneg _) (hen.nonneg _)
  next h => rw [hz z (lt_of_not_ge h),abs_zero,mul_zero,zero_mul]

#print axioms ShiftControl.cost

end NonLocalLib.Application.F4.Weak
