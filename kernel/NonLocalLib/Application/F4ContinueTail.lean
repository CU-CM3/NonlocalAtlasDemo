module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, bounded data and translation in an integrable tail

Bounded measurable functions may be discontinuous away from the domain.
Translations still converge in L¹ against every fixed integrable weight.
The argument truncates both the size and the support of the weight and
uses continuity of translations in ordinary L¹ on the resulting ball.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {u v w : Space n → ℝ} {a x : Space n}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

structure Datum (u : X → ℝ) : Prop where
  meas : Measurable u
  finite : ∃ C > (0:ℝ), ∀ x, |u x| ≤ C

theorem Datum.sub (hu : Datum u) (hv : Datum v) : Datum (u-v) := by
  obtain ⟨A,hA,ha⟩ := hu.finite
  obtain ⟨B,hB,hb⟩ := hv.finite
  exact ⟨hu.meas.sub hv.meas, A+B, by positivity, fun x =>
    (abs_sub (u x) (v x)).trans (add_le_add (ha x) (hb x))⟩

theorem Datum.shift (hu : Datum u) (x : X) : Datum (fun z => u (x+z)) := by
  obtain ⟨C,hC,hc⟩ := hu.finite
  exact ⟨hu.meas.comp (measurable_const.add measurable_id),C,hC,fun z => hc _⟩

theorem Datum.on_ball (hu : Datum u) (x : X) (r : ℝ) : IntegrableOn u (ball x r) vol := by
  obtain ⟨C,_,hc⟩ := hu.finite
  exact IntegrableOn.of_bound measure_ball_lt_top hu.meas.aestronglyMeasurable C
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hc _)

theorem l1_shift (hi : Integrable u vol) (x : X) :
    Tendsto (fun a => ∫ z, |u (a+z)-u (x+z)|) (𝓝 x) (𝓝 0) := by
  let C : C(X,C(X,X)) := (⟨fun z => z.1 + z.2,
    continuous_fst.add continuous_snd⟩ : C(X × X,X)).curry
  let g := hi.toL1 u
  let F := fun a => Lp.compMeasurePreserving (fun z : X => a+z)
    (measurePreserving_add_left volume a) g
  have hF : Continuous F := (continuous_const (y:=g)).compMeasurePreservingLp (g:=C)
    C.continuous (fun a => measurePreserving_add_left volume a) (by norm_num)
  have eq (a) : ∀ᵐ z ∂vol, F a z = u (a+z) :=
    (Lp.coeFn_compMeasurePreserving g (measurePreserving_add_left volume a)).trans
      ((measurePreserving_add_left volume a).quasiMeasurePreserving.ae hi.coeFn_toL1)
  have ht := ((hF.tendsto x).sub_const (F x)).norm
  rw [sub_self,norm_zero] at ht
  refine ht.congr fun a => ?_
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (F a) (F x),eq a,eq x] with z hz ha hx
  rw [hz,Pi.sub_apply,ha,hx,Real.norm_eq_abs]

def rest (w : X → ℝ) (m : ℕ) (z : X) :=
  if ‖z‖ ≤ (m:ℝ) ∧ w z ≤ m then 0 else w z

theorem rest_le (w : X → ℝ) (m : ℕ) (z : X) : |rest w m z| ≤ |w z| := by
  unfold rest; split <;> simp

theorem rest_int (hm : Measurable w) (hw : Integrable w vol) (m : ℕ) :
    Integrable (rest w m) vol := by
  refine hw.abs.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact (Measurable.ite ((measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le hm measurable_const)) measurable_const hm).aestronglyMeasurable
  rw [Real.norm_eq_abs]
  exact rest_le _ _ _

theorem rest_vanish (hm : Measurable w) (hw : Integrable w vol) :
    Tendsto (fun m : ℕ => ∫ z, rest w m z) atTop (𝓝 0) := by
  rw [← integral_zero X ℝ (μ:=vol)]
  apply tendsto_integral_of_dominated_convergence (fun z => |w z|)
    (fun m => (rest_int hm hw m).aestronglyMeasurable) hw.abs
  · exact fun m => Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact rest_le _ _ _
  refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (w z))] with m hr hm
  simp [rest,hr,hm]

def offset (u w : X → ℝ) (x a z : X) := w z * |u (a+z)-u (x+z)|

theorem offset_int (hu : Datum u) (hw : Integrable w vol) (x a : X) :
    Integrable (offset u w x a) vol := by
  obtain ⟨C,_,hc⟩ := hu.finite
  have hm : Measurable (fun z => |u (a+z)-u (x+z)|) := by
    have h := hu.meas
    fun_prop
  refine hw.mul_bdd (c:=C+C) hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub _ _).trans (add_le_add (hc _) (hc _))

theorem weighted_shift (hu : Datum u) (hm : Measurable w) (hw : Integrable w vol)
    (hp : ∀ z, 0 ≤ w z) (x : X) :
    Tendsto (fun a => ∫ z, offset u w x a z) (𝓝 x) (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := hu.finite
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (rest_vanish hm hw).const_mul (C+C)
  rw [mul_zero] at ht
  obtain ⟨m,hsmall⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  let B := ball (0:X) ((m:ℝ)+‖x‖+1)
  let v := B.indicator u
  have hi : Integrable v vol := (hu.on_ball _ _).integrable_indicator measurableSet_ball
  have hlim := (l1_shift hi x).const_mul (m:ℝ)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)),ball_mem_nhds x one_pos] with a ha hd
  have hi₁ := ((hi.comp_add_left a).sub' (hi.comp_add_left x)).abs.const_mul (m:ℝ)
  have hi₂ := (rest_int hm hw m).const_mul (C+C)
  have hle : ∀ z, offset u w x a z ≤
      (m:ℝ)*|v (a+z)-v (x+z)| + (C+C)*rest w m z := by
    intro z
    rw [offset,rest]
    split
    next h =>
      have h₁ : a+z ∈ B := by
        rw [mem_ball,dist_eq_norm] at hd
        apply mem_ball_zero_iff.mpr
        linarith [h.1,norm_sub_norm_le a x,norm_add_le a z]
      have h₂ : x+z ∈ B := mem_ball_zero_iff.mpr (by linarith [h.1,norm_add_le x z])
      simp only [v,indicator_of_mem h₁,indicator_of_mem h₂,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)
    rw [mul_comm (C+C)]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hc _) (hc _))) (hp _))
  have hle' := integral_mono (offset_int hu hw x a) (hi₁.add hi₂) hle
  rw [integral_add' hi₁ hi₂,integral_const_mul,integral_const_mul] at hle'
  have hn : 0 ≤ ∫ z, offset u w x a z :=
    integral_nonneg fun z => mul_nonneg (hp z) (abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact hle'.trans_lt ((add_lt_add ha hsmall).trans_eq (add_halves _))

#print axioms weighted_shift

end NonLocalLib.Application.F4.Viscosity
