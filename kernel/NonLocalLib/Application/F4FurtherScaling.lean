module

public import NonLocalLib.Application.F4FurtherLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, rescaling strict local tests and their exterior values

Normalization acts on viscosity tests by the inverse affine map and
on their full integrals by the exact fractional scaling factor.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel.Pucci

variable {u q : Space n → ℝ} {x y z : Space n} {a b σ C D r c t S T : ℝ}

def atScale (u : X → ℝ) (y : X) (r c : ℝ) (z : X) := c * u (y + r • z)

def pull (q : X → ℝ) (y : X) (r c : ℝ) (z : X) := c⁻¹ * q (r⁻¹ • (z-y))

theorem scale_extremal (hr : 0 < r) (hc : 0 < c) (a b σ : ℝ) (u : X → ℝ) (y x : X) :
    extremal a b σ (atScale u y r c) x =
      r^σ*c * extremal a b σ u (y+r • x) := by
  change extremal a b σ (zoom r c (fun z => u (y+z))) x = _
  rw [extremal_zoom hr hc.le]
  simp only [extremal,integrand,delta_eq,add_assoc,add_sub_assoc]

theorem scale_data (hu : Datum u) (y : X) (r c : ℝ) : Datum (atScale u y r c) := by
  obtain ⟨B,hB,hb⟩ := hu.finite
  refine ⟨?_, |c| * B+1,by positivity,?_⟩
  · have h := hu.meas
    unfold atScale
    fun_prop
  intro z
  rw [atScale,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg c)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem map_dist (hr : 0 < r) (x y z : X) :
    dist (y+r • z) (y+r • x) = r * dist z x := by
  rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,dist_eq_norm]

theorem scale_onto (hr : 0 < r) (y z : X) :
    y + r • (r⁻¹ • (z-y)) = z := by
  rw [smul_inv_smul₀ hr.ne',add_sub_cancel]

theorem scale_pull (hr : 0 < r) (hc : 0 < c) (q : X → ℝ) (y z : X) :
    c * pull q y r c (y+r • z) = q z := by
  rw [pull,add_sub_cancel_left,inv_smul_smul₀ hr.ne',mul_inv_cancel_left₀ hc.ne']

theorem pull_smooth (hr : 0 < r)
    (hq : ContDiffOn ℝ 2 q (closedBall x t)) (y : X) :
    ContDiffOn ℝ 2 (pull q y r c) (closedBall (y+r • x) (r*t)) := by
  unfold pull
  apply contDiffOn_const.mul
  refine hq.comp (f := fun z => r⁻¹ • (z-y)) (by fun_prop) ?_
  intro z hz
  apply mem_closedBall.mpr
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [← map_dist hr x y,scale_onto hr]
  exact hz

theorem patch_scale (hr : 0 < r) (hc : 0 < c) (q u : X → ℝ) (x y : X) (t : ℝ) :
    patch (atScale u y r c) q x t =
      atScale (patch u (pull q y r c) (y+r • x) (r*t)) y r c := by
  ext z
  simp only [patch,atScale,map_dist hr,mul_lt_mul_iff_right₀ hr]
  split
  · exact (scale_pull hr hc _ _ _).symm
  rfl

theorem Supersolution.scale (hu : Supersolution a b σ C T u)
    (hr : 0 < r) (hc : 0 < c) (hd : ∀ z ∈ ball (0:X) S, y + r • z ∈ ball (0:X) T)
    (hCD : r^σ*c*C ≤ D) : Supersolution a b σ D S (atScale u y r c) := by
  refine ⟨scale_data hu.data _ _ _,fun z => mul_nonneg hc.le (hu.nonneg _),?_,?_⟩
  · intro x hx w hw
    have h' : w/c < u (y+r • x) :=
      (div_lt_iff₀ hc).mpr (by rw [mul_comm]; exact hw)
    have hg : ContinuousAt (fun z => y+r • z) x := by fun_prop
    filter_upwards [hg.eventually (hu.lsc _ (hd x hx) _ h')] with z hz
    exact show w < c * u (y+r • z) by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hz
  intro x hx t ht ht' q hq he hh
  have hball : closedBall (y+r • x) (r*t) ⊆ ball (0:X) T := by
    intro z hz
    have h' : r⁻¹ • (z-y) ∈ closedBall x t := by
      apply mem_closedBall.mpr
      apply (mul_le_mul_iff_right₀ hr).mp
      rw [← map_dist hr x y,scale_onto hr]
      exact hz
    simpa only [scale_onto hr] using hd _ (ht' h')
  rw [patch_scale hr hc,scale_extremal hr hc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (hu.lower _ (hd _ hx) _ (mul_pos hr ht) hball _ (pull_smooth hr hq y) ?_ ?_)
    (show 0 ≤ r^σ*c by positivity)) hCD
  · apply (mul_left_cancel₀ hc.ne')
    rw [scale_pull hr hc,he]
    rfl
  intro z hz hz'
  have hdist : dist (r⁻¹ • (z-y)) x < t := by
    apply (mul_lt_mul_iff_right₀ hr).mp
    rw [← map_dist hr x y,scale_onto hr]
    exact hz
  have hne : r⁻¹ • (z-y) ≠ x := by
    intro he'
    exact hz' ((scale_onto hr y z).symm.trans (congrArg (fun w => y+r • w) he'))
  apply (mul_lt_mul_iff_right₀ hc).mp
  have htq := hh _ hdist hne
  rw [atScale,scale_onto hr] at htq
  rw [pull,mul_inv_cancel_left₀ hc.ne']
  exact htq

#print axioms Supersolution.scale

theorem scale_measure (hr : 0 < r) (y : X) {E : Set X} (hm : MeasurableSet E) :
    r^n * volume.real ((fun z => y+r • z) ⁻¹' E) = volume.real E := by
  change r^n * volume.real ((fun z => r • z) ⁻¹' ((fun z => y+z) ⁻¹' E)) = _
  rw [measureReal_def,Measure.addHaar_preimage_smul volume hr.ne',
    (measurePreserving_add_left volume y).measure_preimage hm.nullMeasurableSet,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (by positivity),
    show finrank ℝ X = n from finrank_euclideanSpace_fin,measureReal_def]
  exact mul_inv_cancel_left₀ (by positivity) _

theorem scale_sublevel (hr : 0 < r) (hc : 0 < c) (y : X) (hu : Datum u) (M : ℝ) :
    r^n * volume.real (ball (0:X) 1 ∩ {z | atScale u y r c z ≤ M}) =
    volume.real (ball y r ∩ {z | u z ≤ M/c}) := by
  refine Eq.trans ?_ (scale_measure hr y (measurableSet_ball.inter
    (measurableSet_le hu.meas measurable_const)))
  congr 2
  ext z
  simp only [mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_ball,atScale]
  rw [dist_zero_right,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,
    mul_lt_iff_lt_one_right hr,le_div_iff₀ hc,mul_comm (u _)]

theorem scale_superlevel (hr : 0 < r) (hc : 0 < c) (y : X) (hu : Datum u) (t : ℝ) :
    r^n * volume.real (ball (0:X) 1 ∩ {z | c*t < atScale u y r c z}) =
    volume.real (ball y r ∩ {z | t < u z}) := by
  refine Eq.trans ?_ (scale_measure hr y (measurableSet_ball.inter
    (measurableSet_lt measurable_const hu.meas)))
  congr 2
  ext z
  simp only [mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_ball,atScale]
  rw [dist_zero_right,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,
    mul_lt_iff_lt_one_right hr,mul_lt_mul_iff_right₀ hc]

end NonLocalLib.Application.F4.Weak
