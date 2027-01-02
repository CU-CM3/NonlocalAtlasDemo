module

public import NonLocalLib.Application.A7BallIsotropy
public import NonLocalLib.Application.A7BallWeights
public import NonLocalLib.Application.A7BallPolynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · A radial comparison weight for the angular square
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f : Space → ℝ}

def schur (f : Space → ℝ) (z : Space × Space) :=
  squarePart z.1 z.2 * (1/q z.2) * (q z.1 * (f z.1)^2)

def power (f : Space → ℝ) := ∫ x, q x^2*f x^2 ∂μ

theorem power_nonneg (f : Space → ℝ) : 0 ≤ power f :=
  integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem schur_row (x : Space) :
    (∫ y, squarePart x y * (1/q y) ∂μ) = q x/5*V := by
  have he : (fun y => q y*(1/q y)) =ᵐ[μ] fun _ => (1:ℝ) := by
    filter_upwards [regular] with y hy
    rw [← mul_div_assoc,mul_one,div_self hy.1.ne']
  have hr : Radial (fun y => 1/q y) := by
    intro y z h
    exact congrArg (1 / ·) (radial_q y z h)
  unfold squarePart
  rw [isotropy hr ((integrable_const _).congr he.symm),integral_congr_ae he,int_one]

theorem schur_le {x y : Space} (hx : x ∈ Ω) (hy : 0 < q y) (f : Space → ℝ) :
    ‖schur f (x,y)‖ ≤ (f x)^2 := by
  have hn := q_nonneg x
  have hi : squarePart x y ≤ q x * q y := by
    rw [squarePart,q,q,← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  have ht : squarePart x y * (1/q y) ≤ q x := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hy]
    exact hi
  change ‖squarePart x y * (1/q y) * (q x*(f x)^2)‖ ≤ _
  rw [Real.norm_of_nonneg (by unfold squarePart; positivity)]
  have hh := mul_le_of_le_one_right hn (q_lt hx).le
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_mul_of_nonneg_right ht hn).trans
    (hh.trans (q_lt hx).le))

theorem schur_int (hf : MemLp f 2 μ) : Integrable (schur f) (μ.prod μ) := by
  apply (hf.integrable_sq.comp_fst μ).mono'
  · have hh := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ))
    have hp : Measurable (fun z : Space × Space => squarePart z.1 z.2 *
        (1/q z.2)*q z.1) := by unfold squarePart; fun_prop
    have he : schur f = fun z => squarePart z.1 z.2 * (1/q z.2)*q z.1 * (f z.1)^2 :=
      funext fun z => (mul_assoc _ _ _).symm
    rw [he]
    exact hp.aestronglyMeasurable.mul ((hh.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae inside,
    Measure.quasiMeasurePreserving_snd.ae regular] with z hx hy
  exact schur_le hx hy.1 f

end NonLocalLib.Application.A7.Threshold
