module

public import NonLocalLib.Application.F4ContinueTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the kernel class in (3.6) and the upper extremal operator

We work with the symmetric second-difference normalization of (2.3).
The envelope may be the pointwise supremum from (3.6), or any larger
measurable weight for which the same integral is finite.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {u v w W k : Space n → ℝ} {K : Set (Space n → ℝ)} {a x : Space n}
  {r δ C : ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def levy (W : X → ℝ) (z : X) := (‖z‖^2 / (‖z‖^2+1)) * W z

structure Envelope (K : Set (X → ℝ)) (W : X → ℝ) : Prop where
  nonempty : K.Nonempty
  meas : Measurable W
  nonneg : ∀ z, 0 ≤ W z
  finite : Integrable (levy W) vol
  kernels : ∀ k ∈ K, Measurable k ∧ (∀ z, k (-z) = k z) ∧ (∀ z, 0 ≤ k z ∧ k z ≤ W z)

def small (W : X → ℝ) (r : ℝ) (z : X) := if ‖z‖ < r then ‖z‖^2 * W z else 0
def tail (W : X → ℝ) (r : ℝ) (z : X) := if r ≤ ‖z‖ then W z else 0

theorem Envelope.small_nonneg (h : Envelope K W) (r : ℝ) (z : X) : 0 ≤ small W r z := by
  have := h.nonneg z
  unfold small; split <;> positivity

theorem Envelope.tail_nonneg (h : Envelope K W) (r : ℝ) (z : X) : 0 ≤ tail W r z := by
  have := h.nonneg z
  unfold tail; split <;> positivity

theorem Envelope.tail_meas (h : Envelope K W) (r : ℝ) : Measurable (tail W r) :=
  Measurable.ite (measurableSet_le measurable_const measurable_norm) h.meas measurable_const

theorem Envelope.small_meas (h : Envelope K W) (r : ℝ) : Measurable (small W r) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    ((measurable_norm.pow_const (2:ℕ)).mul h.meas) measurable_const

theorem Envelope.int_small (h : Envelope K W) (r : ℝ) : Integrable (small W r) vol := by
  refine (h.finite.const_mul (r^2+1)).mono' (h.small_meas r).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (h.small_nonneg _ _)]
  have := h.nonneg z
  unfold small levy
  split
  next hr =>
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ this
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) (show 0 ≤ r^2-‖z‖^2 by nlinarith [norm_nonneg z])]
  positivity

theorem Envelope.int_tail (h : Envelope K W) (hr : 0 < r) : Integrable (tail W r) vol := by
  refine (h.finite.const_mul ((r^2+1)/r^2)).mono' (h.tail_meas r).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (h.tail_nonneg _ _)]
  have := h.nonneg z
  unfold tail levy
  split
  next hz =>
    rw [← mul_assoc]
    refine le_mul_of_one_le_left this ?_
    rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
    nlinarith
  positivity

theorem Envelope.small_vanish (h : Envelope K W) :
    Tendsto (fun r : ℝ => ∫ z, small W r z) (𝓝[>] 0) (𝓝 0) := by
  conv_rhs => rw [← integral_zero X ℝ (μ:=vol)]
  refine tendsto_integral_filter_of_dominated_convergence (small W 1)
    (Eventually.of_forall fun r => (h.int_small r).aestronglyMeasurable) ?_ (h.int_small 1) ?_
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (h.small_nonneg _ _)]
    by_cases hz : ‖z‖ < r
    · simp [small,hz,hz.trans hr]
    rw [small,ite_eq_right hz]
    exact h.small_nonneg _ _
  refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
  rcases eq_or_ne z 0 with hz|hz
  · exact Eventually.of_forall fun _ => by simp [small,hz]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
    (norm_pos_iff.mpr hz))] with r hr
  simp [small,hr.not_gt]

def jump (u : X → ℝ) (x z : X) := u (x+z) + u (x+ -z) - 2*u x

def linear (k u : X → ℝ) (x : X) := ∫ z, k z * jump u x z

def plus (K : Set (X → ℝ)) (u : X → ℝ) (x : X) := sSup ((fun k => linear k u x) '' K)

def QuadAt (u : X → ℝ) (x : X) :=
  ∃ L : X →L[ℝ] ℝ, ∃ C > (0:ℝ), ∀ᶠ z in 𝓝 (0:X), |u (x+z)-u x-L z| ≤ C*‖z‖^2

theorem jump_bound (hu : Datum u) (x : X) :
    ∃ C > (0:ℝ), ∀ z, |jump u x z| ≤ C := by
  obtain ⟨B,hB,hb⟩ := hu.finite
  refine ⟨4*B,by positivity,fun z => ?_⟩
  unfold jump
  have h₁ := abs_le.mp (hb (x+z))
  have h₂ := abs_le.mp (hb (x+ -z))
  have h₃ := abs_le.mp (hb x)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem jump_local (h : QuadAt u x) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ z, ‖z‖ < r → |jump u x z| ≤ C*‖z‖^2 := by
  obtain ⟨L,B,hB,hb⟩ := h
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨2*B,by positivity,r,hr,fun z hz => ?_⟩
  have hh' (y : X) (hy : ‖y‖<r) : |u (x+y)-u x-L y| ≤ B*‖y‖^2 := hh (mem_ball_zero_iff.mpr hy)
  have h₁ := abs_le.mp (hh' z hz)
  have hh₂ := hh' (-z) (by simpa)
  rw [map_neg,norm_neg] at hh₂
  have h₂ := abs_le.mp hh₂
  unfold jump
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem jump_meas (hu : Datum u) (x : X) : Measurable (jump u x) := by
  have := hu.meas
  unfold jump
  fun_prop

theorem Envelope.integrable_jump (h : Envelope K W) (hu : Datum u) (hu' : QuadAt u x) :
    Integrable (fun z => W z * |jump u x z|) vol := by
  obtain ⟨B,hB,hb⟩ := jump_bound hu x
  obtain ⟨D,hD,r,hr,hd⟩ := jump_local hu'
  have hm : Measurable (fun z => W z * |jump u x z|) := by
    have := jump_meas hu x
    have := h.meas
    fun_prop
  refine (((h.int_small r).const_mul D).add ((h.int_tail hr).const_mul B)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hn := h.nonneg z
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn (abs_nonneg _)),Pi.add_apply]
  by_cases hz : ‖z‖ < r
  · simp only [small,tail,ite_eq_left hz,ite_eq_right hz.not_ge,mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left (hd _ hz) hn).trans_eq (by ring)
  simp only [small,tail,ite_eq_right hz,ite_eq_left (not_lt.mp hz),mul_zero,zero_add]
  exact (mul_le_mul_of_nonneg_left (hb z) hn).trans_eq (mul_comm _ _)

theorem Envelope.integrable_member (h : Envelope K W) (hu : Datum u)
    (hu' : QuadAt u x) (hk : k ∈ K) :
    Integrable (fun z => k z * jump u x z) vol := by
  refine (h.integrable_jump hu hu').mono'
    (((h.kernels k hk).1.mul (jump_meas hu x))).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have hh := (h.kernels k hk).2.2 z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hh.1]
  exact mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _)

theorem Envelope.member_le (h : Envelope K W) (hu : Datum u)
    (hu' : QuadAt u x) (hk : k ∈ K) : linear k u x ≤ plus K u x := by
  refine le_csSup ⟨∫ z, W z * |jump u x z|,?_⟩ (mem_image_of_mem _ hk)
  rintro _ ⟨j,hj,rfl⟩
  refine integral_mono (h.integrable_member hu hu' hj) (h.integrable_jump hu hu') (fun z => ?_)
  have hh := (h.kernels j hj).2.2 z
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hh.1).trans
    (mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _))

#print axioms Envelope.member_le

end NonLocalLib.Application.F4.Viscosity
