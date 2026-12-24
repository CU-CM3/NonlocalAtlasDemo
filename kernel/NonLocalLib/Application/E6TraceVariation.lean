module

public import NonLocalLib.Application.E6TraceGraph
public import NonLocalLib.Application.E1Variation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E5 / E6 · The trace variation and the elliptic equation

Positive and negative variations turn the minimum of the mixed
functional into the weak resolvent equation. Young's inequality
controls the moving pressure pairing by two fixed p-th powers.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6TraceVariation
open MeasureTheory Real Filter Topology Set E1Best E6Functional E6TraceGraph
open NonLocalLib.Kernel.ImplicitFlow
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {κ : Measure (X × X)} {p t h : ℝ} {q : ℝ≥0∞}
    {u v w : X → ℝ}

def variation (μ : Measure X) (p : ℝ) (u v : X → ℝ) (t : ℝ) :=
  ∫ x, pressure (p-1) (u x+t*v x)*v x ∂μ

theorem moving_bound (hp : 1 < p) (ht : |t| ≤ 1) (x y : ℝ) :
    ‖pressure (p-1) (x+t*y)*y‖ ≤ |y|^p + 2^p*(|x|^p+|y|^p) := by
  rw [Real.norm_eq_abs,abs_mul,magnitude (sub_pos.mpr hp)]
  apply (E12Energy.pair_young hp (abs_nonneg _) (abs_nonneg _)).trans
  apply add_le_add le_rfl
  apply (E1Variation.power_line hp _ _ _).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_of_le_one_left (by positivity) (rpow_le_one (abs_nonneg _) ht
      (zero_lt_one.trans hp).le))) (by positivity)

theorem moving (hp : 1 < p) (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun x => |u x|^p) μ)
    (hj : Integrable (fun x => |v x|^p) μ) :
    ContinuousAt (variation μ p u v) 0 := by
  apply continuousAt_of_dominated
    (F := fun t x => pressure (p-1) (u x+t*v x)*v x)
    (Eventually.of_forall fun t => Measurable.aestronglyMeasurable (by
      unfold pressure; fun_prop))
    _ (hj.add ((hi.add hj).const_mul (2^p)))
  · have h : 0 ≤ p-1 := sub_nonneg.mpr hp.le
    exact Eventually.of_forall fun x => by unfold pressure; fun_prop
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  exact Eventually.of_forall fun x => moving_bound hp ht.le _ _

variable [Fact (1 ≤ q)]

omit [Fact (1 ≤ q)] in
theorem power_secant (hp : Power p q) (u v : Lp ℝ q μ) (hw : Measurable w)
    (he : (v : X → ℝ) =ᵐ[μ] w) (ht : |t| ≤ 1) :
    ‖u+t • v‖^p/p - ‖u‖^p/p ≤ t*variation μ p u w t := by
  have hi := hp.int u
  have hj : Integrable (fun x => |w x|^p) μ :=
    (hp.int v).congr (he.fun_comp (fun z => |z|^p))
  have hk : Integrable (fun x => pressure (p-1) (u x+t*w x)*w x) μ := by
    apply (hj.add ((hi.add hj).const_mul (2^p))).mono'
    · have hu := (Lp.stronglyMeasurable u).measurable
      exact Measurable.aestronglyMeasurable (by unfold pressure; fun_prop)
    exact Eventually.of_forall fun _ => moving_bound hp.strict ht _ _
  rw [hp.energy,hp.energy,← sub_div,← integral_sub (hp.int _) hi,← integral_div,
    variation,← integral_const_mul]
  apply integral_mono_ae (((hp.int (u+t • v)).sub hi).div_const p) (hk.const_mul t)
  filter_upwards [Lp.coeFn_add u (t • v),Lp.coeFn_smul t v,he] with x hx hy hz
  simp only [Pi.sub_apply,hx,Pi.add_apply,hy,Pi.smul_apply,smul_eq_mul,hz]
  rw [div_le_iff₀ hp.positive]
  exact (E1Variation.supporting hp.strict _ _).trans_eq (by ring)

theorem signs {F : ℝ → ℝ} (hc : ContinuousAt F 0)
    (h : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ t*F t) : F 0 = 0 := by
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t*F t := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    exact h t ht.le
  apply le_antisymm
  · apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ))))
    filter_upwards [self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact not_lt.mp fun hpos => (mul_neg_of_neg_of_pos (show t < 0 from ht) hpos).not_ge ht'
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact nonneg_of_mul_nonneg_right ht' ht

theorem equation (hp : Power p q) (hk : κ ≪ μ.prod μ)
    {L : Lp ℝ q μ →L[ℝ] ℝ} {A : State μ κ q}
    (hA : A ∈ graph μ κ q)
    (hmin : ∀ Z ∈ graph μ κ q, cost p h L A ≤ cost p h L Z)
    {W : E5Tests.Energy κ} (hw : E5Tests.Lift κ w W)
    {v : Lp ℝ q μ} (he : (v : X → ℝ) =ᵐ[μ] w) :
    (∫ x, pressure (p-1) (A.1 x)*w x ∂μ) - L v = -⟪h • A.2,W⟫ := by
  let F := fun t : ℝ => variation μ p A.1 w t - L v + h*⟪A.2,W⟫ + t*(h/2*‖W‖^2)
  have hj : Integrable (fun x => |w x|^p) μ :=
    (hp.int v).congr (he.fun_comp (fun z => |z|^p))
  have hc : ContinuousAt F 0 :=
    (((moving hp.strict (Lp.stronglyMeasurable _).measurable hw.meas
      (hp.int A.1) hj).sub continuousAt_const).add continuousAt_const).add
        (continuousAt_id.mul continuousAt_const)
  have hz : F 0 = 0 := by
    apply signs hc
    intro t ht
    have h₁ := hmin _ (E6TraceGraph.line hk hA hw he t)
    have h₂ := power_secant hp A.1 v hw.meas he ht
    simp only [cost,map_add,map_smul,smul_eq_mul,norm_add_sq_real,
      real_inner_smul_right] at h₁
    have ht' : ‖t • W‖^2 = t^2 * ‖W‖^2 := by
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [ht'] at h₁
    unfold F
    linarith only [h₁,h₂]
  simp only [F,variation,zero_mul,add_zero] at hz
  rw [real_inner_smul_left]
  exact eq_neg_of_add_eq_zero_left hz

#print axioms equation

end NonLocalLib.Application.E6TraceVariation
