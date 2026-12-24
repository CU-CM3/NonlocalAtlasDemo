module

public import NonLocalLib.Application.E1
public import NonLocalLib.Application.E2
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 and E2 · Admissibility and finiteness of both power tests

Di Castro, Kuusi and Palatucci, E1 (2016), PDF pp. 3–5, Theorem
1.4 and Definition 2.1. E2 (2014), PDF pp. 6–7, corrected range
p > 1 in (2.11). Only global Sobolev tests with compact support
in the domain are needed here. The diagonal value of the power weight is immaterial. The proof
keeps the original directional kernel in the energy and uses its
two-direction envelope on the right.

The cutoff-error majorant is a convolution with
min(‖h‖,1)^p / ‖h‖^(n+sp). Only one exterior variable may lie in
the support, so a shifted truncation need not itself be in Lp on
the whole space. A localized weight handles the constant level term.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E12Energy
open MeasureTheory Real Set Filter Topology Metric NonLocalLib.Kernel
open Caccioppoli PowerTest TestSplit
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {B : Set E}
    {u v φ : E → ℝ} {K A : E → E → ℝ} {p a L M δ Λ t : ℝ}

/-- Radial density with a=n+sp. -/
def radial (a : ℝ) (h : E) := ‖h‖ ^ (-a)

/-- A Lipschitz cutoff gains a factor of ‖h‖ at small increments. -/
def gain (p a : ℝ) (h : E) := radial a h * min ‖h‖ 1 ^ p

omit [MeasurableSpace E] [BorelSpace E] in
theorem gain_pos (p a : ℝ) (h : E) : 0 ≤ gain p a h :=
  mul_nonneg (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg
    (le_min (norm_nonneg _) zero_le_one) _)

theorem gain_meas (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (p a : ℝ) : Measurable (gain p a : E → ℝ) :=
  (measurable_norm.pow_const _).mul ((measurable_norm.min measurable_const).pow_const _)

theorem gain_int [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (ha : (Module.finrank ℝ E : ℝ) < a) (ha' : a < (Module.finrank ℝ E : ℝ) + p) :
    Integrable (gain p a) μ := by
  let N := Module.finrank ℝ E
  have hd : 1 ≤ N := Module.finrank_pos
  let g := fun r : ℝ => r ^ (-a) * min r 1 ^ p
  change Integrable (fun x => g ‖x‖) μ
  rw [integrable_fun_norm_addHaar μ]
  have n : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_sub hd |>.trans (by simp)
  have h1 : IntegrableOn (fun y : ℝ => y ^ ((N:ℝ)-1-a+p)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by dsimp [N]; linarith)
  have h2 : IntegrableOn (fun y : ℝ => y ^ ((N:ℝ)-1-a)) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi, integrableOn_Ioi_rpow_iff zero_lt_one]
    dsimp [N]
    linarith
  have hnear : IntegrableOn (fun y : ℝ => y ^ (N-1) • g y) (Ioo 0 1) := by
    apply h1.congr_fun _ measurableSet_Ioo
    intro y hy
    dsimp [g]
    rw [min_eq_left hy.2.le,← rpow_natCast,n,← rpow_add hy.1,
      ← rpow_add hy.1]
    congr 1
    ring
  have hfar : IntegrableOn (fun y : ℝ => y ^ (N-1) • g y) (Ici 1) := by
    apply h2.congr_fun _ measurableSet_Ici
    intro y hy
    have hy' := zero_lt_one.trans_le (mem_Ici.mp hy)
    dsimp [g]
    rw [min_eq_right hy,one_rpow,mul_one,← rpow_natCast,n,← rpow_add hy']
    congr 1
  apply (hnear.union hfar).mono_set
  intro x hx
  exact (lt_or_ge x 1).imp (fun h => ⟨hx,h⟩) id

/-- The global fractional Sobolev class, using its two defining integrals. -/
def density (p a : ℝ) (u : E → ℝ) (z : E × E) :=
  radial a (z.1-z.2) * |u z.1 - u z.2| ^ p

structure Space (μ : Measure E) (p a : ℝ) (u : E → ℝ) : Prop where
  measurable : Measurable u
  finite : Integrable (fun x => |u x| ^ p) μ
  seminorm : Integrable (density p a u) (μ.prod μ)

/-- The weak equation is used only for nonnegative global Sobolev
tests compactly supported in B. Finiteness of the pairing is proved below. -/
def Weak (μ : Measure E) (B : Set E) (p a : ℝ) (K : E → E → ℝ) (u : E → ℝ) : Prop :=
  ∀ η, Space μ p a η → HasCompactSupport η → tsupport η ⊆ B → (∀ x, 0 ≤ η x) →
    (∫ z, test K (gradient p u) η z ∂μ.prod μ) = 0

structure Cut (B : Set E) (φ : E → ℝ) (M : ℝ) : Prop where
  constant : 0 ≤ M
  meas : Measurable φ
  pos : ∀ x, 0 ≤ φ x
  bound : ∀ x, φ x ≤ M
  support : ∀ x ∉ B, φ x = 0
  osc : ∀ x y, |φ x - φ y| ≤ M * min ‖x-y‖ 1

structure Shift (u v : E → ℝ) (t : ℝ) : Prop where
  meas : Measurable v
  bound : ∀ x, clip (v x) ≤ |u x| + |t|
  osc : ∀ x y, |clip (v x) - clip (v y)| ≤ |u x - u y|

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem shift_both (hu : Measurable u) (t : ℝ) :
    Shift u (above u t) t ∧ Shift u (below u t) t := by
  constructor
  · refine ⟨hu.sub measurable_const, ?_, ?_⟩
    · intro x
      exact max_le ((le_abs_self _).trans (abs_sub _ _)) (by positivity)
    · intro x y
      exact (abs_max_sub_max_le_abs (u x-t) (u y-t) 0).trans (by rw [sub_sub_sub_cancel_right])
  · refine ⟨measurable_const.sub hu, ?_, ?_⟩
    · intro x
      apply max_le _ (by positivity)
      rw [add_comm]
      exact (le_abs_self _).trans (abs_sub _ _)
    · intro x y
      exact (abs_max_sub_max_le_abs (t-u x) (t-u y) 0).trans
        (by rw [sub_sub_sub_cancel_left,abs_sub_comm])

theorem power_gap (hp : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ M) (hy' : y ≤ M) :
    |x ^ p - y ^ p| ≤ p * M ^ (p-1) * |x-y| := by
  have hp' := zero_lt_one.trans hp
  have hd := sub_nonneg.mpr hp.le
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hx h hp'.le))]
    exact (cutoff hp hx h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hy hy' hd) hp'.le) (sub_nonneg.mpr h))
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hy h hp'.le))]
    exact (cutoff hp hy h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hx hx' hd) hp'.le) (sub_nonneg.mpr h))

omit [BorelSpace E] in
theorem Cut.power (h : Cut B φ M) (hp : 1 < p) :
    Cut B (fun x => φ x ^ p) (p * M ^ (p-1) * M) := by
  have hp' := zero_lt_one.trans hp
  have hm := h.constant
  refine ⟨by positivity,h.meas.pow_const _,fun x => rpow_nonneg (h.pos x) _, ?_, ?_, ?_⟩
  · intro x
    rw [mul_assoc,← split_power hp hm]
    exact (rpow_le_rpow (h.pos x) (h.bound x) hp'.le).trans
      (le_mul_of_one_le_left (rpow_nonneg hm _) hp.le)
  · intro x hx
    rw [h.support x hx,zero_rpow hp'.ne']
  · intro x y
    refine (power_gap hp (h.pos x) (h.pos y) (h.bound x) (h.bound y)).trans ?_
    rw [mul_assoc (p * _)]
    exact mul_le_mul_of_nonneg_left (h.osc x y) (by positivity)

theorem smooth_cut [NormedSpace ℝ E] (hn : ∀ x, 0 ≤ φ x) (hc : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ B) : ∃ M, Cut B φ M := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hc one_ne_zero
  let M := max C (L : ℝ)
  have hh : (L : ℝ) ≤ M := le_max_right _ _
  have hb (x : E) : φ x ≤ M :=
    (le_abs_self (φ x)).trans ((Real.norm_eq_abs _).symm.trans_le ((hC x).trans (le_max_left _ _)))
  refine ⟨M, L.coe_nonneg.trans hh,hc.continuous.measurable,hn,hb,?_,?_⟩
  · intro x hx
    by_contra he
    exact hx (hs (subset_tsupport φ (show x ∈ Function.support φ from he)))
  · intro x y
    rcases le_total ‖x-y‖ 1 with h|h
    · rw [min_eq_left h]
      have hd := hL.dist_le_mul x y
      rw [Real.dist_eq,dist_eq_norm] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    · rw [min_eq_right h,mul_one,abs_sub_le_iff]
      exact ⟨(sub_le_self _ (hn y)).trans (hb x),(sub_le_self _ (hn x)).trans (hb y)⟩

/-- The level correction is paid for only where a cutoff can be nonzero. -/
def weight (B : Set E) (p t : ℝ) (u : E → ℝ) (x : E) :=
  2^p * (|u x|^p + B.indicator (fun _ => 2 * |t|^p) x)

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_nn (B : Set E) (p t : ℝ) (u : E → ℝ) (x : E) :
    0 ≤ weight B p t u x := by
  unfold weight
  apply mul_nonneg (by positivity)
  exact add_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) x)

omit [BorelSpace E] in
theorem weight_int (hB : MeasurableSet B) (hB' : μ B ≠ ⊤)
    (hu : Space μ p a u) (t : ℝ) : Integrable (weight B p t u) μ := by
  have h : IntegrableOn (fun _ : E => 2 * |t|^p) B μ := integrableOn_const hB'
  exact (hu.finite.add (h.integrable_indicator hB)).const_mul _

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem weight_meas (hB : MeasurableSet B) (hu : Measurable u) (p t : ℝ) :
    Measurable (weight B p t u) :=
  measurable_const.mul ((hu.norm.pow_const _).add (measurable_const.indicator hB))

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem Shift.single (hs : Shift u v t) (hp : 0 ≤ p) {x : E} (hx : x ∈ B) :
    clip (v x)^p ≤ weight B p t u x := by
  refine (rpow_le_rpow (nonneg _) (hs.bound x) hp).trans
    ((sum_power hp (abs_nonneg _) (abs_nonneg _)).trans ?_)
  rw [weight,indicator_of_mem hx]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (by
    have := rpow_nonneg (abs_nonneg t) p
    linarith) _) (by positivity)

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem Shift.pair (hs : Shift u v t) (hp : 0 ≤ p) {x y : E} (h : x ∈ B ∨ y ∈ B) :
    clip (v x)^p + clip (v y)^p ≤ weight B p t u x + weight B p t u y := by
  let g : E → ℝ := B.indicator (fun _ => 2 * |t|^p)
  have hg (z : E) : 0 ≤ g z := indicator_nonneg (fun _ _ => by positivity) _
  have he : 2*|t|^p ≤ g x + g y := by
    rcases h with h|h
    · exact (indicator_of_mem h (fun _ => 2 * |t|^p)).symm.trans_le (le_add_of_nonneg_right (hg y))
    · exact (indicator_of_mem h (fun _ => 2 * |t|^p)).symm.trans_le (le_add_of_nonneg_left (hg x))
  have h1 (z : E) := (rpow_le_rpow (nonneg _) (hs.bound z) hp).trans
    (sum_power hp (abs_nonneg _) (abs_nonneg _))
  apply (add_le_add (h1 x) (h1 y)).trans
  change _ ≤ 2^p*(|u x|^p + g x) + 2^p*(|u y|^p + g y)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^p by positivity)]

section Product
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

theorem pair_int {H : E → ℝ} (hm : Measurable H) (hH : Integrable H μ)
    (hg : Integrable (gain p a) μ) :
    Integrable (fun z : E × E => gain p a (z.1-z.2) * (H z.1 + H z.2)) (μ.prod μ) := by
  have h1 : Integrable (fun z : E × E => gain p a (z.1-z.2) * H z.1) (μ.prod μ) := by
    have hmeas : Measurable (fun z : E × E => gain p a (z.1-z.2) * H z.1) :=
      ((gain_meas E p a).comp (measurable_fst.sub measurable_snd)).mul
        (hm.comp measurable_fst)
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun x => (hg.comp_sub_left x).mul_const (H x)), ?_⟩
    have he : (fun x => ∫ y, ‖gain p a (x-y) * H x‖ ∂μ) =
        fun x => (∫ z, ‖gain p a z‖ ∂μ) * ‖H x‖ := by
      funext x
      simp only [norm_mul,integral_mul_const]
      rw [integral_sub_left_eq_self (fun z => ‖gain p a z‖) μ x]
    rw [he]
    exact hH.norm.const_mul _
  have h2 : Integrable (fun z : E × E => gain p a (z.1-z.2) * H z.2) (μ.prod μ) := by
    apply h1.swap.congr
    exact Eventually.of_forall fun z => by
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap,gain,radial]
      rw [norm_sub_rev]
  simpa only [mul_add,Pi.add_def] using h1.add h2

end Product

def residual (p a : ℝ) (v φ : E → ℝ) (z : E × E) :=
  radial a (z.1-z.2) * (clip (v z.1)^p + clip (v z.2)^p) * |φ z.1 - φ z.2|^p

omit [MeasurableSpace E] [BorelSpace E] in
theorem rad_nn (a : ℝ) (x : E) : 0 ≤ radial a x := rpow_nonneg (norm_nonneg _) _

omit [MeasurableSpace E] [BorelSpace E] in
theorem res_nn (p a : ℝ) (v φ : E → ℝ) (z : E × E) : 0 ≤ residual p a v φ z :=
  mul_nonneg (mul_nonneg (rad_nn _ _) (add_nonneg (rpow_nonneg (nonneg _) _)
    (rpow_nonneg (nonneg _) _))) (rpow_nonneg (abs_nonneg _) _)

omit [BorelSpace E] in
theorem res_bound (hp : 0 < p) (hs : Shift u v t) (hc : Cut B φ M)
    (a : ℝ) (z : E × E) : residual p a v φ z ≤
      M^p * (gain p a (z.1-z.2) * (weight B p t u z.1 + weight B p t u z.2)) := by
  by_cases h : z.1 ∈ B ∨ z.2 ∈ B
  · have hw := hs.pair hp.le h
    have hn : 0 ≤ min ‖z.1-z.2‖ 1 := le_min (norm_nonneg _) zero_le_one
    have hg := rpow_le_rpow (abs_nonneg _) (hc.osc z.1 z.2) hp.le
    rw [mul_rpow hc.constant hn] at hg
    have hw' := add_nonneg (weight_nn B p t u z.1) (weight_nn B p t u z.2)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (rad_nn a (z.1-z.2))) hg
      (rpow_nonneg (abs_nonneg _) p) (mul_nonneg (rad_nn _ _) hw')).trans ?_
    unfold gain
    exact le_of_eq (by ring)
  · rw [not_or] at h
    rw [residual,hc.support _ h.1,hc.support _ h.2,sub_self,abs_zero,zero_rpow hp.ne',mul_zero]
    exact mul_nonneg (rpow_nonneg hc.constant _)
      (mul_nonneg (gain_pos _ _ _) (add_nonneg (weight_nn _ _ _ _ _) (weight_nn _ _ _ _ _)))

theorem res_int [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hB : MeasurableSet B) (hB' : μ B ≠ ⊤) (hp : 0 < p)
    (hu : Space μ p a u) (hs : Shift u v t) (hc : Cut B φ M)
    (hg : Integrable (gain p a) μ) : Integrable (residual p a v φ) (μ.prod μ) := by
  have hm := (pair_int (weight_meas hB hu.measurable p t)
    (weight_int hB hB' hu t) hg).const_mul (M^p)
  apply hm.mono'
  · have hφ := hc.meas
    unfold residual radial clip
    have hv := hs.meas
    exact (Measurable.aestronglyMeasurable (by fun_prop))
  · exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (res_nn _ _ _ _ _)]
      exact res_bound hp hs hc a z

/-- Multiply the appropriate clipped translate by a cutoff. -/
def product (v φ : E → ℝ) (x : E) := clip (v x) * φ x

omit [BorelSpace E] in
theorem Cut.product_meas (hc : Cut B φ M) (hv : Measurable v) :
    Measurable (product v φ) := (hv.max measurable_const).mul hc.meas

omit [BorelSpace E] in
theorem product_lp (hp : 0 < p) (hB : MeasurableSet B) (hB' : μ B ≠ ⊤)
    (hu : Space μ p a u) (hs : Shift u v t) (hc : Cut B φ M) :
    Integrable (fun x => |product v φ x|^p) μ := by
  refine ((weight_int hB hB' hu t).mul_const (M^p)).mono'
    (((hc.product_meas hs.meas).norm.pow_const _).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  have hn := nonneg (v x)
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),product,
    abs_of_nonneg (mul_nonneg hn (hc.pos x)),mul_rpow hn (hc.pos x)]
  by_cases hx : x ∈ B
  · exact mul_le_mul (hs.single hp.le hx) (rpow_le_rpow (hc.pos x) (hc.bound x) hp.le)
      (rpow_nonneg (hc.pos x) _) (weight_nn _ _ _ _ _)
  · rw [hc.support x hx,zero_rpow hp.ne',mul_zero]
    exact mul_nonneg (weight_nn _ _ _ _ _) (rpow_nonneg hc.constant _)

omit [BorelSpace E] in
theorem product_est (hp : 0 ≤ p) (hs : Shift u v t) (hc : Cut B φ M) (a : ℝ)
    (z : E × E) : density p a (product v φ) z ≤
      2^p * (M^p * density p a u z + residual p a v φ z) := by
  rcases z with ⟨x,y⟩
  have hn := nonneg (v y)
  have hm := hc.constant
  have h0 : |product v φ x - product v φ y| ≤
      M * |u x - u y| + clip (v y) * |φ x - φ y| := by
    apply (abs_sub_le _ (clip (v y)*φ x) _).trans
    unfold product
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (hc.pos x),abs_of_nonneg hn,
      mul_comm (|clip (v x) - clip (v y)|)]
    exact add_le_add_left (mul_le_mul (hc.bound x) (hs.osc x y) (abs_nonneg _) hm) _
  have h1 := (rpow_le_rpow (abs_nonneg _) h0 hp).trans
    (sum_power hp (mul_nonneg hm (abs_nonneg _)) (mul_nonneg hn (abs_nonneg _)))
  rw [mul_rpow hm (abs_nonneg _),mul_rpow hn (abs_nonneg _)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (rad_nn a (x-y))
  have h3 := mul_nonneg (mul_nonneg (rad_nn a (x-y)) (rpow_nonneg (nonneg (v x)) p))
    (rpow_nonneg (abs_nonneg (φ x-φ y)) p)
  simp only [density,residual]
  linarith only [h2, mul_nonneg (show 0 ≤ (2:ℝ)^p by positivity) h3]

theorem product_space [SecondCountableTopology E]
    (hp : 0 < p) (hB : MeasurableSet B) (hB' : μ B ≠ ⊤)
    (hu : Space μ p a u) (hs : Shift u v t) (hc : Cut B φ M)
    (hr : Integrable (residual p a v φ) (μ.prod μ)) : Space μ p a (product v φ) := by
  have hw := hc.product_meas hs.meas
  refine ⟨hw,product_lp hp hB hB' hu hs hc,?_⟩
  refine (((hu.seminorm.const_mul (M^p)).add hr).const_mul ((2:ℝ)^p)).mono' ?_ ?_
  · unfold density radial
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ density p a (product v φ) z from
      mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _))]
    exact product_est hp.le hs hc a z

omit [BorelSpace E] in
theorem Space.local_l1 (hu : Space μ p a u) (hp : 1 < p) (hB' : μ B ≠ ⊤) :
    Integrable u (μ.restrict B) := by
  have h : IntegrableOn (fun _ : E => (1:ℝ)) B μ := integrableOn_const hB'
  change Integrable _ (μ.restrict B) at h
  refine (h.add hu.finite.restrict).mono' hu.measurable.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs]
  rcases le_total (|u x|) 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (rpow_nonneg (abs_nonneg _) _))
  · exact (self_le_rpow_of_one_le h hp.le).trans (le_add_of_nonneg_left zero_le_one)

theorem pair_young (hp : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y^(p-1)*x ≤ x^p + y^p := by
  rcases le_total x y with h|h
  · apply (mul_le_mul_of_nonneg_left h (rpow_nonneg hy (p-1))).trans
    rw [← split_power hp hy]
    exact le_add_of_nonneg_left (rpow_nonneg hx p)
  · apply (mul_le_mul_of_nonneg_right
      (rpow_le_rpow hy h (sub_nonneg.mpr hp.le)) hx).trans
    rw [← split_power hp hx]
    exact le_add_of_nonneg_right (rpow_nonneg hy p)

theorem flux_abs (hp : 1 < p) (x y : ℝ) : |flux p x y| = |x-y|^(p-1) := by
  rcases le_total y x with h|h
  · rw [PowerTest.positive hp h,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (rpow_nonneg (sub_nonneg.mpr h) _)]
  · rw [PowerTest.swap,abs_neg,abs_sub_comm,PowerTest.positive hp h,
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (rpow_nonneg (sub_nonneg.mpr h) _)]

/-- No lower bound is used. The singular majorant is only an a.e. condition. -/
structure Upper (μ : Measure E) (a Λ : ℝ) (K : E → E → ℝ) : Prop where
  constant : 0 ≤ Λ
  meas : Measurable (fun z : E × E => K z.1 z.2)
  pos : ∀ x y, 0 ≤ K x y
  bound : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 ≤ Λ * radial a (z.1-z.2)

omit [BorelSpace E] in
theorem Upper.envelope [SFinite μ] (hk : Upper μ a Λ K) :
    Upper μ a Λ (E2.envelope K) := by
  refine ⟨hk.constant,hk.meas.max (hk.meas.comp measurable_swap),
    fun x y => (hk.pos x y).trans (le_max_left _ _),?_⟩
  have hi := (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hk.bound)
  filter_upwards [hk.bound,hi] with z hz hw
  refine max_le hz ?_
  change K z.2 z.1 ≤ Λ * radial a (z.2-z.1) at hw
  simpa only [radial,norm_sub_rev z.2 z.1] using hw

omit [BorelSpace E] in
theorem test_int (hp : 1 < p) (hu : Space μ p a u) (hη : Space μ p a φ)
    (hk : Upper μ a Λ K) (hv : Measurable v) (he : ∀ x y, |v x-v y| = |u x-u y|) :
    Integrable (test K (gradient p v) φ) (μ.prod μ) := by
  refine ((hη.seminorm.add hu.seminorm).const_mul Λ).mono' ?_ ?_
  · have h2 := hη.measurable
    have h3 := hk.meas
    unfold test gradient flux clip
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [hk.bound] with z hz
    simp only [Real.norm_eq_abs,test,gradient,abs_mul,flux_abs hp,he,abs_of_nonneg (hk.pos _ _),
      Pi.add_apply,density]
    rw [mul_assoc]
    refine (mul_le_mul hz (pair_young hp (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
      (mul_nonneg hk.constant (rad_nn _ _))).trans ?_
    exact le_of_eq (by ring)

omit [BorelSpace E] in
theorem energy_int (hw : Space μ p a (product v φ)) (hk : Upper μ a Λ K) :
    Integrable (localized p v φ K) (μ.prod μ) := by
  refine (hw.seminorm.const_mul Λ).mono' ?_ ?_
  · change AEStronglyMeasurable (fun z : E × E =>
      K z.1 z.2 * |product v φ z.1 - product v φ z.2|^p) _
    have h1 := hw.measurable
    have h2 := hk.meas
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [hk.bound] with z hz
    rw [Real.norm_eq_abs,localized,abs_of_nonneg (mul_nonneg (hk.pos _ _)
      (rpow_nonneg (abs_nonneg _) _)),density,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz (rpow_nonneg (abs_nonneg _) _)

theorem max_clip (p : ℝ) (x y : ℝ) :
    max (clip x) (clip y)^p ≤ clip x^p + clip y^p := by
  rcases le_total (clip x) (clip y) with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (rpow_nonneg (nonneg _) _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (rpow_nonneg (nonneg _) _)

omit [BorelSpace E] in
theorem error_int (hv : Measurable v) (hφ : Measurable φ)
    (hr : Integrable (residual p a v φ) (μ.prod μ)) (hk : Upper μ a Λ A) :
    Integrable (error p v φ A) (μ.prod μ) := by
  refine (hr.const_mul Λ).mono' ?_ ?_
  · have ha := hk.meas
    unfold error clip
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [hk.bound] with z hz
    have hn := rpow_nonneg
      ((nonneg (v z.1)).trans (le_max_left _ (clip (v z.2)))) p
    have hm := rpow_nonneg (abs_nonneg (φ z.1-φ z.2)) p
    rw [Real.norm_eq_abs,error,abs_of_nonneg (mul_nonneg (mul_nonneg (hk.pos _ _) hn) hm),
      residual,← mul_assoc Λ,← mul_assoc Λ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hz (max_clip p _ _) hn (mul_nonneg hk.constant (rad_nn _ _))) hm

omit [BorelSpace E] in
theorem outside_int [SFinite μ] (hB : MeasurableSet B) (hp : 1 < p)
    (hv : Measurable v) (hc : Cut B φ M)
    (hr : Integrable (residual p a v φ) (μ.prod μ)) (hk : Upper μ a Λ A) :
    Integrable (fun z : E × E => tail p v A z.1 z.2 * multiplier p v φ z.1)
      ((μ.restrict B).prod (μ.restrict Bᶜ)) := by
  rw [Measure.prod_restrict]
  refine ((hr.const_mul Λ).restrict).mono' ?_ ?_
  · have ha := hk.meas
    have hφ := hc.meas
    unfold tail multiplier clip
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_of_ae hk.bound,ae_restrict_mem (hB.prod hB.compl)]
      with z hz hw
    have hn := rpow_nonneg (nonneg (v z.2)) (p-1)
    have hm := rpow_nonneg (hc.pos z.1) p
    have ht := mul_nonneg (mul_nonneg (hk.pos z.1 z.2) hn)
      (mul_nonneg (nonneg (v z.1)) hm)
    rw [Real.norm_eq_abs,tail,multiplier,abs_of_nonneg ht,residual,
      hc.support z.2 hw.2,sub_zero,abs_of_nonneg (hc.pos z.1)]
    refine le_trans (b := Λ * radial a (z.1-z.2) *
      ((clip (v z.1)^p + clip (v z.2)^p) * φ z.1^p)) ?_ (by exact le_of_eq (by ring))
    rw [mul_assoc,← mul_assoc _ (clip (v z.1))]
    exact mul_le_mul hz
      (mul_le_mul_of_nonneg_right (pair_young hp (nonneg _) (nonneg _)) hm)
      (mul_nonneg (mul_nonneg hn (nonneg _)) hm) (mul_nonneg hk.constant (rad_nn _ _))

/-- A tail row has a uniform bound off the diagonal. The two summands
separate the constant shift and the global Lp norm. -/
def shiftCost (p t δ : ℝ) := (1 + 2^p * |t|^p) / (min δ 1)^p
def dataCost (p a δ : ℝ) := 2^p * δ^(-a)

theorem cost_nn (p a t : ℝ) (hd : 0 < δ) :
    0 ≤ shiftCost p t δ ∧ 0 ≤ dataCost p a δ := by
  unfold shiftCost dataCost
  have hx : 0 < min δ 1 := lt_min hd zero_lt_one
  constructor <;> positivity

omit [BorelSpace E] in
theorem tail_major (hp : 1 < p) (ha : 0 ≤ a) (hL : 0 ≤ Λ)
    (hs : Shift u v t) {x y : E} (hd : 0 < δ) (hδ : δ ≤ ‖x-y‖)
    (hy : A x y ≤ Λ * radial a (x-y)) :
    tail p v A x y ≤ Λ * (shiftCost p t δ * gain p a (x-y) + dataCost p a δ * |u y|^p) := by
  have hp' := zero_le_one.trans hp.le
  have hw := nonneg (v y)
  have h1 : clip (v y)^(p-1) ≤ 1 + 2^p * (|u y|^p + |t|^p) := by
    apply le_trans (b := 1 + clip (v y)^p)
    · rcases le_total (clip (v y)) 1 with h|h
      · exact (rpow_le_one hw h (sub_nonneg.mpr hp.le)).trans
          (le_add_of_nonneg_right (rpow_nonneg hw _))
      · exact (rpow_le_rpow_of_exponent_le h (sub_le_self p zero_le_one)).trans
          (le_add_of_nonneg_left zero_le_one)
    · exact add_le_add_right ((rpow_le_rpow hw (hs.bound y) hp').trans
        (sum_power hp' (abs_nonneg _) (abs_nonneg _))) _
  have h2 : radial a (x-y) ≤ δ^(-a) :=
    rpow_le_rpow_of_nonpos hd hδ (neg_nonpos.mpr ha)
  have hd' : 0 < min δ 1 := lt_min hd zero_lt_one
  have h3 : 1 + 2^p * |t|^p ≤ shiftCost p t δ * (min ‖x-y‖ 1)^p := by
    refine le_trans (b := shiftCost p t δ * (min δ 1)^p) ?_
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hd'.le (min_le_min_right _ hδ) hp')
        (cost_nn p a t hd).1)
    rw [shiftCost,div_mul_cancel₀ _ (rpow_pos_of_pos hd' _).ne']
  unfold tail
  refine (mul_le_mul hy h1 (rpow_nonneg hw _) (mul_nonneg hL (rad_nn _ _))).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  unfold gain dataCost
  linarith only [mul_le_mul_of_nonneg_left h3 (rad_nn a (x-y)),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ (2:ℝ)^p * |u y|^p by positivity)]

theorem tail_rows [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (ho : IsOpen B) (hp : 1 < p) (ha : 0 ≤ a) (hu : Space μ p a u)
    (hs : Shift u v t) (hg : Integrable (gain p a) μ) (hk : Upper μ a Λ A)
    (hc : HasCompactSupport φ) (hB : tsupport φ ⊆ B) :
    ∃ b : ℝ, ∀ᵐ x ∂μ, x ∈ tsupport φ →
      Integrable (tail p v A x) (μ.restrict Bᶜ) ∧
      (∫ y in Bᶜ, tail p v A x y ∂μ) ≤ b := by
  obtain ⟨δ,hd,hδ⟩ := IsCompact.exists_thickening_subset_open hc ho hB
  refine ⟨Λ * (shiftCost p t δ * (∫ z, gain p a z ∂μ) +
    dataCost p a δ * (∫ y, |u y|^p ∂μ)),?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hk.bound] with x hx
  intro h
  let f := fun y => Λ * (shiftCost p t δ * gain p a (x-y) + dataCost p a δ * |u y|^p)
  have hf : Integrable f μ := (((hg.comp_sub_left x).const_mul (shiftCost p t δ)).add
      (hu.finite.const_mul (dataCost p a δ))).const_mul _
  have hle : tail p v A x ≤ᵐ[μ.restrict Bᶜ] f := by
    filter_upwards [ae_restrict_of_ae hx,ae_restrict_mem ho.measurableSet.compl] with y hy hy'
    apply tail_major hp ha hk.constant hs hd _ hy
    by_contra! hlt
    apply hy'
    apply hδ
    exact mem_thickening_iff.mpr ⟨x,h,by rwa [dist_comm,dist_eq_norm]⟩
  have hi : Integrable (tail p v A x) (μ.restrict Bᶜ) := by
    apply hf.restrict.mono'
    · have hm := hk.meas.comp (measurable_const.prodMk measurable_id : Measurable
          (fun y : E => (x,y)))
      have hv := hs.meas
      change Measurable (fun y => A x y) at hm
      unfold tail clip
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [hle] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tail p v A x y from
        mul_nonneg (hk.pos _ _) (rpow_nonneg (nonneg _) _))]
      exact hy
  refine ⟨hi,(integral_mono_ae hi hf.restrict hle).trans ?_⟩
  have hn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun y => mul_nonneg hk.constant
    (add_nonneg (mul_nonneg (cost_nn p a t hd).1 (gain_pos _ _ _))
      (mul_nonneg (cost_nn p a t hd).2 (rpow_nonneg (abs_nonneg _) _)))
  apply (setIntegral_le_integral hf hn).trans
  dsimp only [f]
  rw [integral_const_mul,integral_add ((hg.comp_sub_left x).const_mul _)
    (hu.finite.const_mul _),integral_const_mul,integral_const_mul,integral_sub_left_eq_self]

/-- Actual row integrals on the complement. -/
def row (μ : Measure E) (B : Set E) (p : ℝ) (v : E → ℝ) (A : E → E → ℝ) (x : E) :=
  ∫ y in Bᶜ, tail p v A x y ∂μ

def RowBound (μ : Measure E) (B : Set E) (p : ℝ) (v φ : E → ℝ) (A : E → E → ℝ)
    (b : ℝ) : Prop :=
  ∀ᵐ x ∂μ.restrict B, φ x ≠ 0 → row μ B p v A x ≤ b

def RowsFinite (μ : Measure E) (B : Set E) (p : ℝ) (v φ : E → ℝ) (A : E → E → ℝ) : Prop :=
  ∃ b : ℝ, ∀ᵐ x ∂μ, x ∈ tsupport φ →
    Integrable (tail p v A x) (μ.restrict Bᶜ) ∧ row μ B p v A x ≤ b

structure Prepared (μ : Measure E) (B : Set E) (p : ℝ) (u v φ : E → ℝ)
    (K A : E → E → ℝ) : Prop where
  rows : RowsFinite μ B p v φ A
  equation : pairing (μ.restrict B) (μ.restrict Bᶜ) K p u (multiplier p v φ) = 0
  data : ∀ b, RowBound μ B p v φ A b →
    Data (μ.restrict B) (μ.restrict Bᶜ) p v φ K A b

/-- The ordinary real supremum is used whenever the rows are bounded.
The a.e. version also covers kernels with exceptional rows. -/
structure Conclusion (μ : Measure E) (B : Set E) (p : ℝ) (v φ : E → ℝ)
    (K A : E → E → ℝ) : Prop where
  rows : RowsFinite μ B p v φ A
  estimate : ∀ b, RowBound μ B p v φ A b → Estimate (μ.restrict B) p v φ K A b
  supremum : BddAbove (row μ B p v A '' tsupport φ) →
    Estimate (μ.restrict B) p v φ K A (sSup (row μ B p v A '' tsupport φ))

omit [BorelSpace E] in
theorem RowsFinite.bound (h : RowsFinite μ B p v φ A) : ∃ b, RowBound μ B p v φ A b := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  unfold RowBound
  filter_upwards [ae_restrict_of_ae hb] with x hx
  intro h
  exact (hx (subset_tsupport φ h)).2

omit [BorelSpace E] in
theorem conclude (hr : RowsFinite μ B p v φ A)
    (he : ∀ b, RowBound μ B p v φ A b → Estimate (μ.restrict B) p v φ K A b) :
    Conclusion μ B p v φ K A := by
  refine ⟨hr,he,?_⟩
  intro hd
  apply he
  exact Eventually.of_forall fun x hx => le_csSup hd ⟨x,subset_tsupport φ hx,rfl⟩

section FiniteDimensional
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    {Ω : Set E} {s : ℝ}

theorem prepare (hB : IsOpen B) (hB' : μ B ≠ ⊤) (hi : B ⊆ Ω) (hp : 1 < p)
    (ha : 0 ≤ a) (hg : Integrable (gain p a) μ) (hu : Space μ p a u)
    (hw : Weak μ Ω p a K u) (hs : Shift u v t) (he : ∀ x y, |v x-v y| = |u x-u y|)
    (hk : Upper μ a Λ K) (hA : Upper μ a Λ A)
    (hc : Cut B φ M) (hf : HasCompactSupport φ) (ht : tsupport φ ⊆ B) :
    Prepared μ B p u v φ K A := by
  have hm := hB.measurableSet
  have hp' := zero_lt_one.trans hp
  have hr := res_int hm hB' hp' hu hs hc hg
  have hφ := product_space hp' hm hB' hu hs hc hr
  have hη : Space μ p a (multiplier p v φ) := product_space hp' hm hB' hu hs
    (hc.power hp) (res_int hm hB' hp' hu hs (hc.power hp) hg)
  have hz : tsupport (multiplier p v φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    apply subset_tsupport
    intro he
    apply hx
    change φ x = 0 at he
    rw [multiplier,he,zero_rpow hp'.ne',mul_zero]
  have hcomp : HasCompactSupport (multiplier p v φ) :=
    IsCompact.of_isClosed_subset hf (isClosed_tsupport _) hz
  have hn (x : E) : 0 ≤ multiplier p v φ x := mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)
  refine ⟨tail_rows hB hp ha hu hs hg hA hf ht,?_,?_⟩
  · rw [pairing,Measure.restrict_add_restrict_compl hm]
    exact hw _ hη hcomp (hz.trans (ht.trans hi)) hn
  · intro b hb
    refine ⟨hc.pos,?_,hk.pos,?_,?_,?_,hη.local_l1 hp hB',
      outside_int hm hp hs.meas hc hr hA,hb⟩
    · filter_upwards [ae_restrict_mem hm.compl] with x hx
      exact hc.support x hx
    · rw [Measure.restrict_add_restrict_compl hm]
      exact test_int hp hu hη hk hs.meas he
    · rw [Measure.prod_restrict]
      exact (energy_int hφ hk).restrict
    · rw [Measure.prod_restrict]
      exact (error_int hs.meas hc.meas hr hA).restrict

def order (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (s p : ℝ) :=
  (Module.finrank ℝ E : ℝ) + s*p

theorem both [Nontrivial E] (hB : IsOpen B) (hB' : μ B ≠ ⊤) (hi : B ⊆ Ω)
    (hp : 1 < p) (hs : s ∈ Ioo (0:ℝ) 1) (hu : Space μ p (order E s p) u)
    (hw : Weak μ Ω p (order E s p) K u) (hk : Upper μ (order E s p) Λ K)
    (hA : Upper μ (order E s p) Λ A) (t : ℝ)
    (hn : ∀ x, 0 ≤ φ x) (hc : ContDiff ℝ 1 φ) (hf : HasCompactSupport φ)
    (ht : tsupport φ ⊆ B) :
    Prepared μ B p u (above u t) φ K A ∧ Prepared μ B p u (below u t) φ K A := by
  have hp' := zero_lt_one.trans hp
  have ha : (Module.finrank ℝ E : ℝ) < order E s p := lt_add_of_pos_right _ (mul_pos hs.1 hp')
  have ha' : order E s p < (Module.finrank ℝ E : ℝ) + p := by
    exact add_lt_add_right (mul_lt_of_lt_one_left hp' hs.2) _
  have hn' : 0 ≤ order E s p := (Nat.cast_nonneg _).trans ha.le
  have hg := gain_int μ ha ha'
  obtain ⟨M,hM⟩ := smooth_cut hn hc hf ht
  obtain ⟨h1,h2⟩ := shift_both hu.measurable t
  refine ⟨prepare hB hB' hi hp hn' hg hu hw h1 ?_ hk hA hM hf ht,
    prepare hB hB' hi hp hn' hg hu hw h2 ?_ hk hA hM hf ht⟩
  · intro x y
    simp only [above,sub_sub_sub_cancel_right]
  · intro x y
    simp only [below,sub_sub_sub_cancel_left]
    rw [abs_sub_comm]

end FiniteDimensional

end NonLocalLib.Application.E12Energy
