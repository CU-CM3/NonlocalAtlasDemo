module

public import NonLocalLib.Application.F5StationaryDeletion
public import NonLocalLib.Application.F5StationaryCoordinate
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, translation of a smooth scalar test

Differentiate in the translation variable only. The resulting
integral is the flux of a vector field supported in the enlarged ball.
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

def translated (f : X → ℝ) (h : X) (t : ℝ) (y : X) := f (y+t • h)

theorem translated_smooth (hf : ContDiff ℝ 1 f) (h : X) (t : ℝ) :
    ContDiff ℝ 1 (translated f h t) := hf.comp (contDiff_id.add contDiff_const)

theorem translated_active (hsub : tsupport f ⊆ closedBall x r)
    (hy : y+t • h ∈ tsupport f) :
    dist y x ≤ r + |t| * ‖h‖ := by
  have hh := mem_closedBall.mp (hsub hy)
  have ht := dist_triangle y (y+t • h) x
  rw [dist_comm y (y+t • h),dist_eq_norm (y+t • h) y,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs] at ht
  linarith

theorem translated_support (hsub : tsupport f ⊆ closedBall x r) (h : X) (t : ℝ) :
    tsupport (translated f h t) ⊆ closedBall x (r+|t| *‖h‖) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  exact mem_closedBall.mpr (translated_active hsub (subset_tsupport _ hz))

theorem translate_rate (hf : WeightFn f) (h y : X) (t : ℝ) :
    HasDerivAt (fun t => translated f h t y) (fderiv ℝ f (y+t • h) h) t := by
  have hg : HasDerivAt (fun s => y+s • h) h t := by
    simpa using ((hasDerivAt_id' t).smul_const h).const_add y
  exact (hf.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hg

theorem translated_compact (hsub : tsupport f ⊆ closedBall x r) (h : X) (t : ℝ) :
    HasCompactSupport (translated f h t) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (translated_support hsub _ _)

theorem translate_integral (hf : WeightFn f) (hsub : tsupport f ⊆ closedBall x r)
    (E : Set X) (h : X) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ y in E, translated f h s y)
      (∫ y in E, fderiv ℝ f (y+t • h) h) t := by
  have hc : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsub
  have hd := hf.smooth.continuous_fderiv one_ne_zero
  obtain ⟨D,hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  let K := closedBall x (r+2*‖h‖)
  let G := K.indicator (fun _ => D*‖h‖)
  have hi : Integrable G := (integrableOn_const
    (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hme : Continuous (fun y => fderiv ℝ f (y+t • h) h) :=
    (hd.comp (continuous_id.add continuous_const)).clm_apply continuous_const
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := translated f h) (F' := fun s y => fderiv ℝ f (y+s • h) h)
    (Ioo_mem_nhds (show -2 < t by linarith [ht.1]) (show t < 2 by linarith [ht.2]))
    (Eventually.of_forall fun s => (translated_smooth hf.smooth h s).continuous.aestronglyMeasurable)
    (((translated_smooth hf.smooth h t).continuous.integrable_of_hasCompactSupport
      (translated_compact hsub h t)).integrableOn)
    hme.aestronglyMeasurable (ae_of_all _ fun y s hs => ?_) hi.integrableOn
      (ae_of_all _ fun y s _ => translate_rate hf h y s)).2
  by_cases hy : y ∈ K
  · rw [show G y = D*‖h‖ from indicator_of_mem hy _]
    exact ((fderiv ℝ f _).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
  have hh : y+s • h ∉ tsupport f := by
    intro hw
    apply hy
    exact mem_closedBall.mpr ((translated_active hsub hw).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨hs.1.le,hs.2.le⟩) (norm_nonneg _))))
  have he := (notMem_tsupport_iff_eventuallyEq.mp hh).fderiv_eq (𝕜 := ℝ)
  simp [he,G,hy]

theorem translated_flux (b : OrthonormalBasis (Fin n) ℝ X) (hf : WeightFn f)
    (hsub : tsupport f ⊆ closedBall x r) (E : Set X) (h : X) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ y in E, translated f h s y)
      (flux b E (fun y => translated f h t y • h)) t := by
  have he : div b (fun y => translated f h t y • h) =
      fun y => fderiv ℝ f (y+t • h) h := by
    funext y
    rw [rank_div b ((translated_smooth hf.smooth h t).differentiable one_ne_zero _)]
    have hd : HasFDerivAt (fun z : X => z+t • h) (ContinuousLinearMap.id ℝ X) y :=
      (hasFDerivAt_id y).add_const _
    have hg := (hf.smooth.differentiable one_ne_zero (y+t • h)).hasFDerivAt.comp y hd
    exact congrArg (fun A : X →L[ℝ] ℝ => A h) hg.fderiv
  rw [flux,he]
  exact translate_integral hf hsub E h ht

theorem Approx.translate (m : Approx b Ω E) (hsub : tsupport f ⊆ closedBall x r)
    (hf : WeightFn f) (hf' : ∀ z, |f z| ≤ 1)
    (hg : WeightFn g) (hg' : ∀ z, 0 ≤ g z) (h1 : ∀ z ∈ closedBall x (r+δ), 1 ≤ g z)
    (ho : closedBall x (r+δ) ⊆ Ω) (hh : ‖h‖ ≤ δ) :
    (∫ y in E, f y) ≤ (∫ y in E, f (y+h)) + δ*m.area g := by
  have ht (t : ℝ) := translated_flux (t := t) b hf hsub E h
  have hle : ∀ t ∈ Ico (0:ℝ) 1, ‖flux b E (fun y => translated f h t y • h)‖ ≤ δ*m.area g := by
    intro t htt
    have hs : tsupport (translated f h t) ⊆ closedBall x (r+δ) := by
      apply (translated_support hsub h t).trans
      exact closedBall_subset_closedBall (add_le_add le_rfl
        ((mul_le_of_le_one_left (norm_nonneg _) (by rw [abs_of_nonneg htt.1]; exact htt.2.le)).trans hh))
    let V (y : X) := translated f h t y • h
    have hv : Regular Ω V :=
      ⟨(translated_smooth hf.smooth h t).smul contDiff_const,
        (translated_compact hsub h t).smul_right,
        (tsupport_smul_subset_left (translated f h t) (fun _ => h)).trans (hs.trans ho)⟩
    have hb (z : X) : ‖V z‖ ≤ (δ • g) z := by
      rw [Pi.smul_apply,smul_eq_mul]
      by_cases hz : z ∈ closedBall x (r+δ)
      · unfold V translated
        rw [norm_smul,Real.norm_eq_abs]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (hf' _)).trans hh).trans
          (le_mul_of_one_le_right ((norm_nonneg _).trans hh) (h1 z hz))
      have he : translated f h t z = 0 := (notMem_tsupport_iff_eventuallyEq.mp
        (show z ∉ tsupport (translated f h t) from fun h' => hz (hs h'))).eq_of_nhds
      rw [show V z = 0 by simp [V,he],norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans hh) (hg' _)
    have hu := m.flux_le (hg.scale δ) hv hb
    have hl := m.flux_le (hg.scale δ) hv.neg (fun z => by simpa using hb z)
    rw [m.area_scale hg] at hu hl
    rw [flux_neg] at hl
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨neg_le.mp hl,hu⟩
  have hd := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht' => (ht t ht').hasDerivWithinAt) hle
  simp only [translated,zero_smul,one_smul,add_zero,Real.norm_eq_abs,abs_le] at hd
  linarith [hd.1]

#print axioms Approx.translate

end NonLocalLib.Application.F5.ClassicalArea
