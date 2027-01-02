module

public import NonLocalLib.Application.A7BallMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Continuity in the linear coefficient of the excess
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {a : ℝ}

def I (n : ℕ) (a : ℝ) := ∫ x, q x^n / D a x ∂μ
def offset (a : ℝ) := I 1 a / I 0 a
def variance (a : ℝ) := I 2 a - offset a * I 1 a

theorem D_pos (ha : 0 ≤ a) {x : Space} (hx : 0 < q x) : 0 < D a x := by
  unfold D
  positivity

theorem moment_le (n : ℕ) (ha : 0 ≤ a) :
    ∀ᵐ x ∂μ, ‖q x^n / D a x‖ ≤ 1/(q x)^2 := by
  filter_upwards [regular] with x hx
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hx.1.le _) (D_pos ha hx.1).le)]
  rw [div_le_div_iff₀ (D_pos ha hx.1) (pow_pos hx.1 2),one_mul]
  refine (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)).trans ?_
  unfold D
  nlinarith [mul_nonneg hx.1.le ha]

theorem moment_int (n : ℕ) (ha : 0 ≤ a) :
    Integrable (fun x => q x^n / D a x) μ :=
  inv2_int.mono' (((q_cont.measurable.pow_const n).div (D_cont a).measurable).aestronglyMeasurable)
    (moment_le n ha)

theorem I_pos (n : ℕ) (ha : 0 ≤ a) : 0 < I n a := by
  have hn : ∀ᵐ x ∂μ, 0 < q x^n / D a x :=
    regular.mono (fun _ hx => div_pos (pow_pos hx.1 _) (D_pos ha hx.1))
  have hb : 0 ≤ᵐ[μ] fun x => q x^n / D a x := hn.mono fun _ hx => hx.le
  refine (integral_nonneg_of_ae hb).lt_of_ne fun he => ?_
  have heq := (integral_eq_zero_iff_of_nonneg_ae hb (moment_int n ha)).mp he.symm
  have hnz : NeZero μ := ⟨by
    intro hz
    have h := vol_pos
    rw [V,hz] at h
    simp at h⟩
  obtain ⟨x,hx,hy⟩ := (hn.and heq).exists
  exact hx.ne' hy

theorem I_cont (n : ℕ) : ContinuousOn (I n) (Icc 0 (1/2)) := by
  refine continuousOn_of_dominated (s:=Icc (0:ℝ) (1/2))
    (F:=fun a x => q x^n / D a x) (bound:=fun x => 1/q x^2)
    (fun a ha => (moment_int n ha.1).aestronglyMeasurable)
    (fun a ha => moment_le n ha.1) inv2_int ?_
  filter_upwards [regular] with x hx
  apply ContinuousOn.div continuousOn_const
  · unfold D
    fun_prop
  exact fun a ha => (D_pos ha.1 hx.1).ne'

theorem variance_cont : ContinuousOn variance (Icc 0 (1/2)) :=
  (I_cont 2).sub (((I_cont 1).div (I_cont 0) (fun _ ha => (I_pos 0 ha.1).ne')).mul (I_cont 1))

end NonLocalLib.Application.A7.Threshold
