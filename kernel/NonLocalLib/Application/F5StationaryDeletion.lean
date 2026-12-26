module

public import NonLocalLib.Application.F5StationaryRadius
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, upper area bounds from deleting a ball

Compare with deleting a closed ball whose right shells have
controlled volume. Smooth radial approximations treat the new
boundary while keeping the competitor itself fixed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem trim_limit (b : OrthonormalBasis (Fin n) ℝ X) (x : X)
    (E : Set X) (hv : Field Ω V) (ht : 0 < t) :
    Tendsto (fun d => ∫ y in E, outsideRamp x t d y * div b V y)
      (𝓝[>] (0:ℝ)) (𝓝 (flux b (E \ closedBall x t) V)) := by
  let G := (closedBall x t)ᶜ.indicator (div b V)
  have he : flux b (E \ closedBall x t) V = ∫ y in E, G y := by
    rw [flux,show E \ closedBall x t = (closedBall x t)ᶜ ∩ E by ext; simp; tauto]
    unfold G
    rw [integral_indicator measurableSet_closedBall.compl,
      Measure.restrict_restrict measurableSet_closedBall.compl]
  rw [he]
  have hi := (int_div b hv.smooth hv.compact).integrableOn (s := E)
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖div b V y‖)
    (Eventually.of_forall fun d => (ramp_weight x t d).smooth.continuous.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun d => ae_of_all _ fun y => ?_) hi.norm (ae_of_all _ fun y => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (ramp_range x y t d).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_range x y t d).2
  apply tendsto_const_nhds.congr'
  by_cases hy : y ∈ closedBall x t
  · filter_upwards [self_mem_nhdsWithin] with d hd
    rw [ramp_inner ht hd hy,zero_mul]
    exact indicator_of_notMem (show y ∉ (closedBall x t)ᶜ from fun h => h hy) _
  have hh : 0 < dist y x - t := sub_pos.mpr (lt_of_not_ge (fun h => hy (mem_closedBall.mpr h)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with d hd h
  have h' : y ∉ closedBall x (t+d) := fun hz =>
    (not_lt.mpr (mem_closedBall.mp hz)) (by change d < _ at h; linarith)
  rw [ramp_outer ht hd h',one_mul]
  exact indicator_of_mem (show y ∈ (closedBall x t)ᶜ from hy) _

theorem Approx.trim (m : Approx b Ω E) (x : X) (ht : 0 < t) (hd : 0 < d)
    (hL : 0 < L) (hb : slopeBound L) (hM : volume.real
      (E ∩ (closedBall x (t+d) \ closedBall x t)) ≤ M*d)
    (hv : Field Ω V) (hf : WeightFn f) (h1 : ∀ z, f z ≤ 1)
    (hs : ∀ z ∉ closedBall x t, f z = 0) :
    (∫ y in E, outsideRamp x t d y * div b V y) ≤ m.total - m.area f + 2*L*M := by
  let g := outsideRamp x t d
  let S := closedBall x (t+d) \ closedBall x t
  have hg : WeightFn g := ramp_weight _ _ _
  have hreg := hv.regular.smul hg.smooth
  have hle : flux b E (g • V) ≤ m.total - m.area f := by
    have hu := (weight_const n 1).sub hf
    have hh : ∀ z, ‖(g • V) z‖ ≤ 1 - f z := by
      intro z
      change ‖g z • V z‖ ≤ 1 - f z
      rw [norm_smul_of_nonneg (ramp_range _ _ _ _).1]
      by_cases hz : z ∈ closedBall x t
      · rw [ramp_inner ht hd hz,zero_mul]
        exact sub_nonneg.mpr (h1 _)
      rw [hs z hz,sub_zero]
      exact (mul_le_of_le_one_right (ramp_range _ _ _ _).1 (hv.bound z)).trans
        (ramp_range _ _ _ _).2
    have hc := m.flux_le hu hreg hh
    rwa [m.area_sub (weight_const n 1) hf,m.area_const,one_mul] at hc
  have hi := (int_div b hv.smooth hv.compact).integrableOn (s := E)
  have hj : Integrable (fun z => g z * div b V z) ((vol).restrict E) :=
    hi.bdd_mul hg.smooth.continuous.measurable.aestronglyMeasurable
      (c := 1) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (ramp_range x z t d).1]
        exact (ramp_range _ _ _ _).2)
  have hs' : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  have hfin : ((vol).restrict E) S ≠ ⊤ := by
    rw [Measure.restrict_apply hs']
    exact measure_ne_top_of_subset (inter_subset_left.trans sdiff_subset)
      (isCompact_closedBall _ _).measure_lt_top.ne
  have hc := (integrableOn_const (C := 2*L/d) hfin).integrable_indicator hs'
  have hk := (int_div b hreg.smooth hreg.compact).integrableOn (s := E)
  have hcmp := integral_mono hj (hk.add hc) (fun y => by
    change g y * div b V y ≤ div b (g • V) y + S.indicator (fun _ => 2*L/d) y
    rw [div_smul b (hg.smooth.differentiable one_ne_zero _) (hv.smooth.differentiable one_ne_zero _)]
    have hd' : |fderiv ℝ g y (V y)| ≤ S.indicator (fun _ => 2*L/d) y :=
      ramp_deriv_bound hL hb ht hd (hv.bound y)
    linarith [(abs_le.mp hd').1])
  simp only [Pi.add_apply] at hcmp
  rw [integral_add hk hc,integral_indicator hs',Measure.restrict_restrict hs',
    setIntegral_const,smul_eq_mul,inter_comm S E] at hcmp
  change volume.real (E ∩ S) ≤ M*d at hM
  refine hcmp.trans (add_le_add hle ?_)
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*L by positivity)]

theorem Approx.area_upper (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r) (hd : 0 < d)
    (hx : closedBall x (r+d) ⊆ Ω) (hf : WeightFn f) (h1 : ∀ z, f z ≤ 1)
    (hs : ∀ z ∉ closedBall x r, f z = 0) :
    m.area f * d ≤ 2*L * diskMass E x (r+d) := by
  by_contra! h
  have hh : diskMass E x (r+d) / d < m.area f / (2*L) :=
    (div_lt_div_iff₀ hd (by positivity)).mpr (by linarith)
  obtain ⟨M,hM,hM'⟩ := exists_between hh
  obtain ⟨t,ht,hvol⟩ := choose_radius he x hr hd ((div_lt_iff₀ hd).mp hM)
  have ht' : 0 < t := hr.trans_le ht.1
  have hab : Bounds b Ω (E \ closedBall x t) (m.total-m.area f + 2*L*M) := by
    intro V hv
    apply le_of_tendsto (trim_limit b x E hv ht')
    have hh' := sub_pos.mpr ht.2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hh')] with δ hδ hδ'
    exact m.trim x ht' hδ hL hb (hvol δ hδ (by change δ < _ at hδ'; linarith)) hv hf h1
      (fun z hz => hs z (fun h' => hz (closedBall_subset_closedBall ht.1 h')))
  have hp := m.compare _ (he.diff measurableSet_closedBall)
    ⟨closedBall x t,isCompact_closedBall _ _,
      (closedBall_subset_closedBall ht.2.le).trans hx,fun z hz => by simp [hz]⟩ _ hab
  linarith [(lt_div_iff₀ (by positivity : 0 < 2*L)).mp hM']

#print axioms Approx.area_upper

end NonLocalLib.Application.F5.ClassicalArea
