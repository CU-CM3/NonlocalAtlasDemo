module

public import NonLocalLib.Application.E8FifthAttractor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# E8 · From Green majorants to the uniform row condition

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
The singular part of (29) has an integrable translation envelope
on bounded domains in the subcritical range. The translation lemma
also accepts any other integrable envelope. It does not invoke a
formal power bound in a logarithmic borderline case.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {μ : Measure X} {G : X → X → ℝ}
    {J : X → ℝ} {a b s C ε : ℝ}

theorem row_tail (hm : Measurable J) (hj : Integrable J) (hn : ∀ z, 0 ≤ J z)
    (hε : 0 < ε) : ∃ B > (0:ℝ), (∫ z, max (J z-B) 0) ≤ ε := by
  have he : Tendsto (fun B : ℝ => ∫ z, max (J z-B) 0) atTop (𝓝 (∫ _ : X, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence J ?_ ?_ hj ?_
    · exact Eventually.of_forall (fun _ =>
        ((hm.sub measurable_const).max measurable_const).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
      apply Eventually.of_forall
      intro z
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ hb) (hn _)
    apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (J z)] with B hB
    exact (max_eq_right (sub_nonpos.mpr hB)).symm
  rw [integral_zero] at he
  obtain ⟨B,hB,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (he.eventually (gt_mem_nhds hε))).exists
  exact ⟨B,hB,h.le⟩

theorem translate {F : X → ℝ} (hμ : μ ≤ volume)
    (hj : Integrable J) (hn : ∀ z, 0 ≤ J z) (hm : Measurable F) (hf : ∀ y, 0 ≤ F y)
    (x : X) (hb : ∀ᵐ y ∂μ, F y ≤ J (x-y)) :
    Integrable F μ ∧ (∫ y, F y ∂μ) ≤ ∫ z, J z := by
  have hi := hj.comp_sub_left x
  have hi' := hi.mono_measure hμ
  have hh := hi'.mono_nonneg hm.aestronglyMeasurable (Eventually.of_forall hf) hb
  refine ⟨hh,(integral_mono_ae hh hi' hb).trans ?_⟩
  apply (integral_mono_measure hμ (Eventually.of_forall (fun y => hn (x-y))) hi).trans_eq
  exact integral_sub_left_eq_self _ _ _

theorem green_of_majorant (hμ : μ ≤ volume)
    (hg : Measurable (Function.uncurry G)) (hn : ∀ x y, 0 ≤ G x y)
    (hp : ∀ x, ∀ᵐ y ∂μ, 0 < G x y) (hs : ∀ x y, G x y = G y x)
    (hm : Measurable J) (hj : Integrable J) (hJ : ∀ z, 0 ≤ J z)
    (hh : ∀ x, ∃ c, ∀ᵐ y ∂μ, G x y ≤ J (c-y)) :
    ∃ K, Green μ G K := by
  have hme (x : X) : Measurable (G x) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have h (x : X) : Integrable (G x) μ ∧ (∫ y, G x y ∂μ) ≤ ∫ z, J z := by
    obtain ⟨c,hc⟩ := hh x
    exact translate hμ hj hJ (hme x) (hn x) c hc
  refine ⟨1+(∫ z, J z),add_pos_of_pos_of_nonneg one_pos (integral_nonneg hJ),
    hg,hn,hp,hs,fun x => (h x).1,fun x => (h x).2.trans
      (le_add_of_nonneg_left zero_le_one),?_⟩
  intro ε hε
  obtain ⟨B,hB,hb⟩ := row_tail hm hj hJ hε
  refine ⟨B,hB,?_⟩
  intro x
  obtain ⟨c,hc⟩ := hh x
  have hn' (z : X) : 0 ≤ max (J z-B) 0 := le_max_right _ _
  have hi : Integrable (fun z => max (J z-B) 0) := hj.mono_nonneg
    ((hm.sub measurable_const).max measurable_const).aestronglyMeasurable
    (Eventually.of_forall hn')
    (Eventually.of_forall fun z => max_le (sub_le_self _ hB.le) (hJ _))
  exact (translate hμ hi hn' (((hme x).sub measurable_const).max measurable_const)
    (fun _ => le_max_right _ _) c (hc.mono fun _ hw => max_le_max
      (sub_le_sub hw le_rfl) le_rfl)).2.trans hb

theorem power_majorant [Nontrivial X] (hs : 0 < s) (hC : 0 ≤ C) (b : ℝ) :
    Integrable ((ball (0:X) b).indicator
      (fun z : X => C*‖z‖^(-((finrank ℝ X:ℝ)-2*s)))) := by
  have hd : 1 ≤ finrank ℝ X := finrank_pos (R:=ℝ) (M:=X)
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  refine integrableOn_ball_of_norm_le_rpow (C:=C) (α:=(finrank ℝ X:ℝ)-2*s)
    hd (by linarith only [hs]) ?_ ((measurable_const.mul (measurable_id.norm.pow_const _)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  exact (Real.norm_of_nonneg (by positivity)).le

#print axioms green_of_majorant
#print axioms power_majorant

end NonLocalLib.Application.E8Fifth
