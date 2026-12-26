module

public import NonLocalLib.Application.H9ContinueVolterraLeft
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Interchanging fractional integration and causal convolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

variable {K : ℝ → E →L[ℂ] E} {u : ℝ → E}

def crossed (K : ℝ → E →L[ℂ] E) (u : ℝ → E) (t α s r : ℝ) :=
  if r < s then gammaWeight α r • K (t-s) (u (s-r)) else 0

theorem crossed_int (hK : Continuous K) (hu : ContinuousOn u (Icc 0 t))
    (ha : 0 < α) (ht : 0 < t) :
    Integrable (Function.uncurry (crossed K u t α))
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
  let S := {q : ℝ × ℝ | q.2 < q.1}
  let μ := volume.restrict (Set.Ioo 0 t)
  let U := fun s => u (max 0 (min t s))
  have hU : Continuous U := hu.comp_continuous (by fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le ht.le (min_le_left _ _)⟩)
  let P := fun q : ℝ × ℝ => K (t-q.1) (U (q.1-q.2))
  have hp : Continuous P := by unfold P; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := 0) (b := t)).prod
    (isCompact_Icc (a := 0) (b := t))).exists_bound_of_continuousOn hp.continuousOn
  have hh : ∀ᵐ q ∂μ.prod μ, q ∈ Set.Ioo 0 t ×ˢ Set.Ioo 0 t := by
    unfold μ
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hg : Integrable (fun q : ℝ × ℝ => gammaWeight α q.2) (μ.prod μ) :=
    Integrable.comp_snd (gamma_integrable ha ht) μ
  have hi : Integrable (fun q : ℝ × ℝ => gammaWeight α q.2 • P q) (μ.prod μ) := by
    apply (hg.norm.mul_const C).mono' (hg.aestronglyMeasurable.smul hp.aestronglyMeasurable)
    filter_upwards [hh] with q hq
    change ‖gammaWeight α q.2 • P q‖ ≤ ‖gammaWeight α q.2‖ * C
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (hC q ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩) (norm_nonneg _)
  apply (hi.indicator (s := S) (measurableSet_lt measurable_snd measurable_fst)).congr
  filter_upwards [hh] with q hq
  by_cases h : q.2 < q.1
  · rw [indicator_of_mem (show q ∈ S from h)]
    have hx := (sub_le_self q.1 hq.2.1.le).trans hq.1.2.le
    simp only [Function.uncurry,crossed,ite_eq_left h,P,U,min_eq_right hx,
      max_eq_right (sub_nonneg.mpr h.le)]
  rw [indicator_of_notMem (show q ∉ S from h)]
  exact (ite_eq_right h).symm

variable [CompleteSpace E]

theorem crossed_first (K : ℝ → E →L[ℂ] E) (hu : ContinuousOn u (Icc 0 t))
    (ha : 0 < α) (hs : s ∈ Ioo 0 t) :
    (∫ r in Ioo 0 t, crossed K u t α s r) = K (t-s) (fracI α u s) := by
  have he : crossed K u t α s =
      (Set.Iio s).indicator (fun r => K (t-s) (gammaWeight α r • u (s-r))) := by
    funext r
    by_cases h : r < s
    · rw [indicator_of_mem (show r ∈ Set.Iio s from h),map_smul]
      exact ite_eq_left h
    rw [indicator_of_notMem (show r ∉ Set.Iio s from h)]
    exact ite_eq_right h
  have hi := frac_int_on ha hs.1 (hu.mono (Icc_subset_Icc le_rfl hs.2.le))
  rw [he,setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,min_eq_right hs.2.le,
    ContinuousLinearMap.integral_comp_comm _ hi]
  rfl

omit [CompleteSpace E] in
theorem crossed_second (K : ℝ → E →L[ℂ] E) (u : ℝ → E) (α : ℝ)
    (hr : r ∈ Ioo 0 t) :
    (∫ s in Ioo 0 t, crossed K u t α s r) =
      gammaWeight α r • duhamel K u (t-r) := by
  let f := fun s => K (t-r-s) (u s)
  have he : (fun s => crossed K u t α s r) =
      (Set.Ioi r).indicator (fun s => gammaWeight α r • f (s-r)) := by
    funext s
    by_cases h : r < s
    · rw [indicator_of_mem (show s ∈ Set.Ioi r from h),crossed,ite_eq_left h]
      simp only [f,show t-r-(s-r) = t-s by ring]
    rw [indicator_of_notMem (show s ∉ Set.Ioi r from h)]
    exact ite_eq_right h
  rw [he,setIntegral_indicator measurableSet_Ioi,Ioo_inter_Ioi,max_eq_right hr.1.le,
    integral_smul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.2.le,
    intervalIntegral.integral_comp_sub_right f r,sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hr.2.le),integral_Ioc_eq_integral_Ioo]
  rfl

theorem duhamel_frac (hK : Continuous K) (hu : ContinuousOn u (Icc 0 t))
    (ha : 0 < α) (ht : 0 < t) :
    duhamel K (fracI α u) t = duhamel (fracI α K) u t := by
  rw [← frac_duhamel hK (hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ha ht]
  refine Eq.trans ?_ ((integral_integral_swap (f := crossed K u t α)
    (crossed_int hK hu ha ht)).trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ioo (fun _ hs => (crossed_first K hu ha hs).symm)
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hr => crossed_second K u α hr)

theorem duhamel_frac_int (hK : Continuous K) (hu : ContinuousOn u (Icc 0 t))
    (ha : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun r => K (t-r) (fracI α u r)) (Ioo 0 t) :=
  IntegrableOn.congr_fun (crossed_int hK hu ha ht).integral_prod_left
    (fun _ hs => crossed_first K hu ha hs) measurableSet_Ioo

#print axioms duhamel_frac

end NonLocalLib.Application.H9Continue
