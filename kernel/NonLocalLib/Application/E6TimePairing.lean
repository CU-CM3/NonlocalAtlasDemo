module

public import NonLocalLib.Application.E6MildTests
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E6 · Differentiating a time-dependent test against an L¹ path

A fixed spatial test can be differentiated by the evolution equation.
Allowing the test itself to move adds its partial time derivative.
The extra product of the two increments, divided by the time step,
is bounded by a constant times the L¹ increment of the path.

This argument requires no norm derivative of the path in L¹.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6TimePairing
open MeasureTheory Filter Set Topology Real E6Mild
open NonLocalLib.Kernel.ImplicitFlow

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m M L : ℝ} {b c : X → ℝ}

def lin (μ : Measure X) (b : X → ℝ) (u : Lp ℝ 1 μ) := ∫ x, u x * b x ∂μ

theorem order_one (μ : Measure X) (b : X → ℝ) (u : Lp ℝ 1 μ) :
    dual μ 1 b u = lin μ b u := by
  simp only [dual,identity,lin]

structure Bounded (b : X → ℝ) (M : ℝ) : Prop where
  measurable : Measurable b
  bound : ∀ x, |b x| ≤ M

theorem Bounded.finite (hb : Bounded b M) (u : Lp ℝ 1 μ) :
    Integrable (fun x => u x * b x) μ :=
  (L1.integrable_coeFn u).mul_bdd hb.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb.bound x)

theorem lin_sub (hb : Bounded b M) (hc : Bounded c L) (u : Lp ℝ 1 μ) :
    lin μ (fun x => b x - c x) u = lin μ b u - lin μ c u := by
  rw [lin,lin,lin,← integral_sub (hb.finite u) (hc.finite u)]
  simp only [mul_sub]

theorem Bounded.estimate (hb : Bounded b M) (u v : Lp ℝ 1 μ) :
    |lin μ b u - lin μ b v| ≤ dist u v * M := by
  have hi : Integrable (fun x => |u x-v x|) μ :=
    ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).abs
  have he : (∫ x, |u x-v x| ∂μ) = dist u v := by
    rw [dist_eq_norm,L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx,Real.norm_eq_abs]
    rfl
  rw [lin,lin,← integral_sub (hb.finite u) (hb.finite v),← Real.norm_eq_abs,
    ← he,← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((hb.finite u).sub (hb.finite v)).norm (hi.mul_const M)
  intro x
  simp only [Pi.sub_apply,Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb.bound x) (abs_nonneg _)

theorem Bounded.bound_path (hb : Bounded b M) (u : Lp ℝ 1 μ) :
    |lin μ b u| ≤ ‖u‖ * M := by
  have hz : lin μ b (0 : Lp ℝ 1 μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  simpa only [hz,sub_zero,dist_zero_right] using hb.estimate u 0

theorem dual_bound (hb : Profile μ b M) (hm : 0 < m) (hm1 : m ≤ 1)
    (u : Lp ℝ 1 μ) : |dual μ m b u| ≤ 4*M*‖u‖^m := by
  have hz : dual μ m b (0 : Lp ℝ 1 μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    rw [hx,Pi.zero_apply,pressure_zero,zero_mul]
  simpa only [hz,sub_zero,dist_zero_right] using hb.continuity hm hm1 u 0

theorem dual_continuous (hb : Profile μ b M) (hm : 0 < m) (hm1 : m ≤ 1) :
    Continuous (dual μ m b) := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have he : Tendsto (fun v => dist v u) (𝓝 u) (𝓝 0) := by
    simpa only [id_eq,dist_self] using
      ((continuous_id.dist continuous_const).tendsto u :
        Tendsto (fun v => dist v u) (𝓝 u) (𝓝 (dist u u)))
  have hh := (he.rpow_const (p := m) (Or.inr hm.le)).const_mul (4*M)
  rw [zero_rpow hm.ne',mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => dist_nonneg) (fun v => by rw [Real.dist_eq]; exact hb.continuity hm hm1 v u)

variable {U : ℝ → Lp ℝ 1 μ} {B D : ℝ → X → ℝ} {t Z : ℝ}

theorem lin_continuous (hU : Continuous U) (hB : ∀ t, Bounded (B t) M)
    (hc : ∀ x, Continuous (fun s => B s x)) : Continuous (fun t => lin μ (B t) (U t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h₀ : ContinuousAt (fun s => lin μ (B s) (U t)) t := by
    apply continuousAt_of_dominated (F := fun s x => U t x * B s x)
      (Eventually.of_forall fun s => ((hB s).finite (U t)).aestronglyMeasurable)
      _ ((L1.integrable_coeFn (U t)).abs.mul_const M)
    · exact Eventually.of_forall fun x => (continuous_const.mul (hc x)).continuousAt
    · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left ((hB s).bound x) (abs_nonneg _)
  have h₁ : Tendsto (fun s => dist (U s) (U t) * M) (𝓝 t) (𝓝 0) := by
    simpa only [dist_self,zero_mul] using
      ((hU.tendsto t).dist (tendsto_const_nhds (x := U t))).mul_const M
  have h₂ : Tendsto (fun s => lin μ (B s) (U s) - lin μ (B s) (U t)) (𝓝 t) (𝓝 0) := by
    apply squeeze_zero_norm (fun s => ?_) h₁
    rw [Real.norm_eq_abs]
    exact (hB s).estimate _ _
  have h₃ := h₂.add h₀.tendsto
  simpa only [ContinuousAt,sub_add_cancel,zero_add] using h₃

theorem moving_test (hB : ∀ t, Bounded (B t) M) (hD : ∀ t, Bounded (D t) L)
    (hd : ∀ t x, HasDerivAt (fun s => B s x) (D t x) t)
    (u : Lp ℝ 1 μ) (t : ℝ) :
    HasDerivAt (fun s => lin μ (B s) u) (lin μ (D t) u) t := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => u x * B s x) (F' := fun s x => u x * D s x)
    (μ := μ) (x₀ := t) univ_mem
    (Eventually.of_forall (fun s => ((hB s).finite u).aestronglyMeasurable))
    ((hB t).finite u) ((hD t).finite u).aestronglyMeasurable
    (by
      refine Eventually.of_forall fun x s _ => ?_
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left ((hD s).bound x) (abs_nonneg _))
    ((L1.integrable_coeFn u).abs.mul_const L)
    (Eventually.of_forall fun x s _ => (hd s x).const_mul (u x))
  exact h.2

theorem product (hU : Continuous U) (hB : ∀ t, Bounded (B t) M)
    (hD : ∀ t, Bounded (D t) L) (hd : ∀ t x, HasDerivAt (fun s => B s x) (D t x) t)
    (h : HasDerivAt (fun s => lin μ (B t) (U s)) Z t) :
    HasDerivAt (fun s => lin μ (B s) (U s)) (lin μ (D t) (U t) + Z) t := by
  let e := fun s => (lin μ (B s) (U s) - lin μ (B t) (U s)) -
    (lin μ (B s) (U t) - lin μ (B t) (U t))
  have he (s : ℝ) : |e s| ≤ dist (U s) (U t) * (L * |s-t|) := by
    have hb : Bounded (fun x => B s x - B t x) (L * |s-t|) := by
      refine ⟨(hB s).measurable.sub (hB t).measurable,?_⟩
      intro x
      have hv := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ => (hd r x).hasDerivWithinAt)
        (fun r _ => show ‖D r x‖ ≤ L by rw [Real.norm_eq_abs]; exact (hD r).bound x)
        (mem_univ t) (mem_univ s)
      simpa only [Real.norm_eq_abs] using hv
    have hw := hb.estimate (U s) (U t)
    rw [lin_sub (hB s) (hB t),lin_sub (hB s) (hB t)] at hw
    exact hw
  have herr : Tendsto (fun s => e s / (s-t)) (𝓝[≠] t) (𝓝 0) := by
    have hu : Tendsto (fun s => dist (U s) (U t) * L) (𝓝[≠] t) (𝓝 0) := by
      simpa only [dist_self,zero_mul] using (((hU.tendsto t).mono_left nhdsWithin_le_nhds).dist
        (tendsto_const_nhds (x := U t))).mul_const L
    apply squeeze_zero_norm' _ hu
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hn : s ≠ t := hs
    rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),mul_assoc]
    exact he s
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim := ((moving_test hB hD hd (U t) t).tendsto_slope.add h.tendsto_slope).add herr
  rw [add_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun s => ?_)
  simp only [slope_def_field,e]
  ring

#print axioms product

end NonLocalLib.Application.E6TimePairing
