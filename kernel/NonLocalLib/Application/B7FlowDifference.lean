module

public import NonLocalLib.Application.B7FlowStopping
public import NonLocalLib.Application.B7FlowConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Uniform control of differences of regularized solution paths
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}


variable {u d : Paths T V} {x : H}

def sample (J : V →L[ℝ] H) (x : H) (d : Paths T V) (n : ℕ) (t : ℝ) :=
  J (resolvent J n (adjoint J x + past d t))

theorem Primitive.regular_energy (hu : Primitive J x u d)
    (P : V →L[ℝ] V) (hp : ∀ v, gram J (P v) = P (gram J v)) (t : ℝ) :
    ‖J (P (adjoint J x + past d t))‖^2 ≤ ‖J (P (adjoint J x))‖^2 +
      (‖lift T (P.comp (gram J)) u‖^2 + ‖lift T (P.comp (gram J)) d‖^2) := by
  let Y := J.comp P
  let a := Y (adjoint J x)
  let U := lift T (P.comp (gram J)) u
  let D := lift T (P.comp (gram J)) d
  change ‖Y (_ + _)‖^2 ≤ ‖a‖^2 + (‖U‖^2 + ‖D‖^2)
  rw [map_add,← lift_past,norm_primitive]
  apply add_le_add le_rfl
  have hi := (norm_sq_int U).1.add (norm_sq_int D).1
  rw [← (norm_sq_int U).2,← (norm_sq_int D).2,← integral_add (norm_sq_int U).1 (norm_sq_int D).1,
    ← integral_const_mul]
  have hj : Integrable (fun r => ⟪a+past (lift T Y d) r,lift T Y d r⟫) (clock T) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (fixed T a + left (lift T Y d)) (lift T Y d)).congr
    filter_upwards [Lp.coeFn_add (fixed T a) (left (lift T Y d)),
      fixed_ae (T := T) a,left_ae (lift T Y d)] with r ha hb hc
    rw [ha,Pi.add_apply,hb,hc]
  refine le_trans (integral_mono_ae ((hj.const_mul 2).integrableOn) hi.integrableOn ?_)
    (setIntegral_le_integral hi (Eventually.of_forall fun r => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine ae_restrict_of_ae ?_
  filter_upwards [hu,lift_ae (P.comp (gram J)) u,lift_ae (P.comp (gram J)) d,
    lift_ae Y d] with r hr hu hd ht
  change 2 * ⟪Y (adjoint J x)+past (lift T Y d) r,lift T Y d r⟫ ≤ ‖U r‖^2 + ‖D r‖^2
  rw [lift_past,← map_add,← hr,ht]
  have he : ⟪Y (gram J (u r)),Y (d r)⟫ = ⟪U r,D r⟫ := by
    unfold U D Y
    rw [hu,hd]
    simp only [comp_apply]
    rw [← gram_pair J,← gram_symmetric J,hp]
  rw [he]
  nlinarith only [real_inner_le_norm (U r) (D r),sq_nonneg (‖U r‖ - ‖D r‖)]

theorem Primitive.distance (hu : Primitive J x u d) (n m : ℕ) (t : ℝ) :
    ‖sample J x d n t - sample J x d m t‖^2 ≤
      ‖smoothH J n x - smoothH J m x‖^2 +
      (‖lift T (smooth J n) u - lift T (smooth J m) u‖^2 +
       ‖lift T (smooth J n) d - lift T (smooth J m) d‖^2) := by
  let P := resolvent J n - resolvent J m
  have hp (v : V) : gram J (P v) = P (gram J v) := by
    simp only [P,sub_apply,map_sub,resolve_comm]
  have hq (w : Paths T V) : lift T (P.comp (gram J)) w =
      lift T (smooth J n) w - lift T (smooth J m) w := by
    apply Lp.ext
    filter_upwards [lift_ae (P.comp (gram J)) w,lift_ae (smooth J n) w,lift_ae (smooth J m) w,
      Lp.coeFn_sub (lift T (smooth J n) w) (lift T (smooth J m) w)] with r ha hb hc hd
    rw [ha,hd,Pi.sub_apply,hb,hc]
    rfl
  have h := hu.regular_energy P hp t
  rw [hq,hq] at h
  simpa only [P,sub_apply,map_sub,sample,smoothH,comp_apply] using h

end NonLocalLib.Application.B7.Flow
