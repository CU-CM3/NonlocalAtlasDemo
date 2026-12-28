module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · An elementary critical power estimate for the zero extension

For each x, integrate over a ball whose volume is inversely proportional
to the critical power of the value at x. This gives a whole-space
bound directly from the double integral, with no smoothness required.
The parameter t is twice the fractional order.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Metric Filter

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
def ballSize (d : ℕ) := volume.real (ball (0:Space d) 1)
def power (d : ℕ) (t : ℝ) := 2 / (1-t/d)

variable {d : ℕ} {t p R : ℝ} {u : Space d → ℝ}

def loss (t : ℝ) (u : Space d → ℝ) (z : Space d × Space d) :=
  (u z.1-u z.2)^2 / dist z.1 z.2 ^ ((d:ℝ)+t)

theorem loss_pos (t : ℝ) (u : Space d → ℝ) (z : Space d × Space d) :
    0 ≤ loss t u z := div_nonneg (sq_nonneg _) (by positivity)

theorem ball_pos (d : ℕ) : 0 < ballSize d :=
  ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem ball_scale (x : Space d) (hR : 0 < R) :
    volume.real (ball x R) = R ^ (d:ℝ) * ballSize d := by
  rw [Measure.real_def,volume.addHaar_ball_of_pos x hR,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin,rpow_natCast]
  rfl

theorem jump_control (ht : 0 < t) (hR : 0 < R) (x y : Space d) (hxy : y ∈ ball x R) :
    (u x - u y)^2 ≤ R^((d:ℝ)+t) * loss t u (x,y) := by
  by_cases he : x = y
  · subst y
    simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using
      mul_nonneg (rpow_nonneg hR.le ((d:ℝ)+t)) (loss_pos t u (x,x))
  have hdist : dist x y < R := by simpa [mem_ball,dist_comm] using hxy
  have hp : 0 < dist x y := dist_pos.mpr he
  calc
    _ = dist x y ^ ((d:ℝ)+t) * loss t u (x,y) :=
      (mul_div_cancel₀ _ (rpow_pos_of_pos hp _).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le hdist.le (by positivity))
      (loss_pos ..)

theorem separate (ht : 0 < t) (hp : 0 < p) (hscale : p*(t/d)+2=p)
    (hR : 0 < R) (x y : Space d) (hy : y ∈ ball x R) (hx : 0 < |u x|) :
    |u x|^p ≤ (2:ℝ)^p * |u y|^p +
      (4 * (|u x|^p)^(t/d) * R^((d:ℝ)+t)) * loss t u (x,y) := by
  rcases le_or_gt |u x| (2*|u y|) with h|h
  · refine (rpow_le_rpow hx.le h hp.le).trans ?_
    rw [mul_rpow (by norm_num) (abs_nonneg _)]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (loss_pos ..))
  have hb : |u x| ≤ 2*|u x-u y| := by linarith [abs_sub_abs_le_abs_sub (u x) (u y)]
  have hz := pow_le_pow_left₀ hx.le hb 2
  rw [mul_pow,sq_abs (u x-u y)] at hz
  have h2 : |u x|^2 ≤ 4*(R^((d:ℝ)+t)*loss t u (x,y)) := by
    linarith only [hz,jump_control (u:=u) ht hR x y hy]
  apply le_add_of_nonneg_of_le (by positivity)
  calc
    _ = (|u x|^p)^(t/d) * |u x|^2 := by
      rw [← rpow_mul hx.le,← rpow_two,← rpow_add hx,hscale]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h2 (rpow_nonneg
      (rpow_nonneg hx.le p) (t/d))).trans_eq (by ring)

def moment (p : ℝ) (u : Space d → ℝ) := ∫ x, |u x|^p
def row (t : ℝ) (u : Space d → ℝ) (x : Space d) := ∫ y, loss t u (x,y)

theorem ball_bound (ht : 0 < t) (hp : 0 < p) (hscale : p*(t/d)+2=p)
    (hR : 0 < R) (x : Space d) (hx : 0 < |u x|)
    (hi : Integrable (fun y => |u y|^p) volume)
    (hj : Integrable (fun y => loss t u (x,y)) volume) :
    R^(d:ℝ)*ballSize d*|u x|^p ≤ (2:ℝ)^p * moment p u +
      (4 * (|u x|^p)^(t/d) * R^((d:ℝ)+t)) * row t u x := by
  let c := 4 * (|u x|^p)^(t/d) * R^((d:ℝ)+t)
  let f := fun y => (2:ℝ)^p * |u y|^p + c * loss t u (x,y)
  have hf : Integrable f volume := (hi.const_mul _).add (hj.const_mul _)
  have hn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun y =>
    add_nonneg (by positivity) (mul_nonneg (by unfold c; positivity) (loss_pos ..))
  have hb := setIntegral_mono_on (f:=fun _ => |u x|^p)
    (integrableOn_const measure_ball_lt_top.ne) hf.integrableOn measurableSet_ball
    (fun y hy => separate ht hp hscale hR x y hy hx)
  rw [setIntegral_const,smul_eq_mul,ball_scale x hR] at hb
  refine hb.trans ((setIntegral_le_integral hf hn).trans_eq ?_)
  unfold f
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  rfl

#print axioms ball_bound

end NonLocalLib.Application.N11.Critical
