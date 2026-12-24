module

public import NonLocalLib.Application.E1Admissible
public import NonLocalLib.Kernel.ImplicitEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Variations of the double integral

Admissible perturbations remain in the Sobolev class. The moving
weak pairing is continuous at zero by domination by the two original
energy densities. Convexity bounds the secant by this moving pairing,
so differentiation of the singular kernel integral is unnecessary.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1Variation
open MeasureTheory Real Set Filter Topology E1Range E12Energy E1Admissible
open NonLocalLib.Kernel Caccioppoli PowerTest TestSplit ImplicitFlow
open scoped ENNReal

variable {p a Λ t : ℝ}

theorem power_line (hp : 1 < p) (x y t : ℝ) :
    |x+t*y|^p ≤ 2^p*(|x|^p+|t|^p*|y|^p) := by
  have h := split_bound (zero_lt_one.trans hp).le (abs_add_le x (t*y))
  rwa [abs_mul t y,mul_rpow (abs_nonneg t) (abs_nonneg y)] at h

theorem flux_pressure (p x y : ℝ) : flux p x y = pressure (p-1) (x-y) := by
  rw [flux,clip,clip,pressure,neg_sub]

theorem supporting (hp : 1 < p) (x y : ℝ) :
    |x|^p - |y|^p ≤ p*(x-y)*pressure (p-1) x := by
  have h := ImplicitFlow.support (sub_pos.mpr hp) x y
  rw [potential,potential,sub_add_cancel,← sub_div,div_le_iff₀ (zero_lt_one.trans hp)] at h
  exact h.trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
    {g u v w : E → ℝ} {Ω : Set E} {K : E → E → ℝ}

def line (u v : E → ℝ) (t : ℝ) (x : E) := u x+t*v x

omit [NormedAddCommGroup E] [MeasurableSpace E] in
theorem line_sub (u v : E → ℝ) (t : ℝ) (x y : E) :
    line u v t x - line u v t y = (u x-u y)+t*(v x-v y) := by
  unfold line
  ring

variable [BorelSpace E] [SecondCountableTopology E]

theorem line_mem (hp : 1 < p) (hu : Space μ p a u) (hv : Space μ p a v) (t : ℝ) :
    Space μ p a (line u v t) := by
  have hm : Measurable (line u v t) := hu.measurable.add (measurable_const.mul hv.measurable)
  refine ⟨hm,?_,?_⟩
  · apply ((hu.finite.add (hv.finite.const_mul (|t|^p))).const_mul (2^p)).mono'
      (show Measurable (fun x => |line u v t x|^p) by fun_prop).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
      exact power_line hp _ _ _
  apply ((hu.seminorm.add (hv.seminorm.const_mul (|t|^p))).const_mul (2^p)).mono'
  · have hm' : Measurable (fun z : E × E => line u v t z.1 - line u v t z.2) :=
      (hm.comp measurable_fst).sub (hm.comp measurable_snd)
    have hr : AEStronglyMeasurable (fun z : E × E => radial a (z.1-z.2)) (μ.prod μ) := by
      unfold radial
      exact Measurable.aestronglyMeasurable (by fun_prop)
    exact hr.mul ((continuous_abs.measurable.comp hm').pow_const _).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    simp only [Real.norm_eq_abs,density,Pi.add_apply,
      abs_of_nonneg (mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)),line_sub]
    exact (mul_le_mul_of_nonneg_left (power_line hp _ _ _) (rad_nn _ _)).trans_eq (by ring)

theorem line_admissible (hp : 1 < p) (hu : Admissible μ Ω p a g u)
    (hv : Admissible μ Ω p a 0 v) (t : ℝ) :
    Admissible μ Ω p a g (line u v t) := by
  refine ⟨line_mem hp hu.1 hv.1 _,?_⟩
  filter_upwards [hu.2,hv.2] with x hx hy
  intro h
  rw [line,hx h,hy h,Pi.zero_apply,mul_zero,add_zero]

omit [BorelSpace E] [SecondCountableTopology E] in
theorem line_pair (hp : 1 < p) (hK : Upper μ a Λ K) (u v : E → ℝ)
    (ht : |t| ≤ 1) (z : E × E) :
    ‖test K (gradient p (line u v t)) v z‖ ≤
      energy p K v z + 2^p*(energy p K u z + energy p K v z) := by
  rw [Real.norm_eq_abs,test,gradient,abs_mul,abs_mul,flux_abs hp,
    abs_of_nonneg (hK.pos _ _),mul_assoc]
  apply (mul_le_mul_of_nonneg_left (pair_young hp (abs_nonneg _) (abs_nonneg _))
    (hK.pos _ _)).trans
  rw [line_sub]
  have h₁ := (power_line hp (u z.1-u z.2) (v z.1-v z.2) t).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_left (rpow_nonneg (abs_nonneg _) _)
        (rpow_le_one (abs_nonneg t) ht (zero_lt_one.trans hp).le))) (by positivity))
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) (hK.pos _ _)).trans_eq
    (by unfold energy; ring)

def pairing (μ : Measure E) (p : ℝ) (K : E → E → ℝ) (u v : E → ℝ) :=
  ∫ z, test K (gradient p u) v z ∂μ.prod μ

theorem moving (hp : 1 < p) (hK : Upper μ a Λ K)
    (hu : Space μ p a u) (hv : Space μ p a v) :
    ContinuousAt (fun t => pairing μ p K (line u v t) v) 0 := by
  have hi := E1Admissible.energy_int hu hK
  have hj := E1Admissible.energy_int hv hK
  apply continuousAt_of_dominated (F := fun t z => test K (gradient p (line u v t)) v z)
    (Eventually.of_forall fun t =>
      (test_int hp (line_mem hp hu hv t) hv hK (line_mem hp hu hv t).measurable
        (fun _ _ => rfl)).aestronglyMeasurable)
    _ (hj.add ((hi.add hj).const_mul (2^p)))
  · refine Eventually.of_forall fun z => ?_
    have hp' : 0 ≤ p-1 := sub_nonneg.mpr hp.le
    unfold test gradient flux clip line
    fun_prop
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  exact Eventually.of_forall (line_pair hp hK u v ht.le)

omit [BorelSpace E] [SecondCountableTopology E] in
theorem secant (hp : 1 < p) (hK : Upper μ a Λ K)
    (hu : Space μ p a u) (hv : Space μ p a v) (hw : Space μ p a w)
    (h : ∀ x, u x - w x = t*v x) :
    cost μ p K u - cost μ p K w ≤ p*t*pairing μ p K u v := by
  rw [cost,cost,pairing,← integral_sub (E1Admissible.energy_int hu hK)
    (E1Admissible.energy_int hw hK),← integral_const_mul]
  apply integral_mono ((E1Admissible.energy_int hu hK).sub (E1Admissible.energy_int hw hK))
    ((test_int hp hu hv hK hu.measurable (fun _ _ => rfl)).const_mul _)
  intro z
  simp only [Pi.sub_apply,energy,test,gradient,flux_pressure,← mul_sub]
  have he : u z.1-u z.2-(w z.1-w z.2) = t*(v z.1-v z.2) := by
    linarith only [h z.1,h z.2]
  have hs := supporting hp (u z.1-u z.2) (w z.1-w z.2)
  rw [he] at hs
  exact (mul_le_mul_of_nonneg_left hs (hK.pos _ _)).trans_eq (by ring)

#print axioms secant
#print axioms moving

end NonLocalLib.Application.E1Variation
