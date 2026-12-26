module

public import NonLocalLib.Application.H9ContinueVolterraPolynomial
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Integrating a source convolution on a time triangle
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

variable {K : ℝ → E →L[ℂ] E} {D : ℝ → E}

theorem op_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → E}
    {A : X → E →L[ℂ] E} (hA : AEStronglyMeasurable A μ)
    (hg : Integrable g μ) {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) :
    Integrable (fun x => A x (g x)) μ := by
  have hm : AEStronglyMeasurable (fun x => A x (g x)) μ :=
    (show Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.prodMk hg.aestronglyMeasurable)
  apply (hg.norm.const_mul C).mono' hm
  filter_upwards [hb] with x hx
  exact ((A x).le_opNorm (g x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def duhamel (K : ℝ → E →L[ℂ] E) (D : ℝ → E) (t : ℝ) :=
  ∫ r in Ioo 0 t, K (t-r) (D r)

theorem duhamel_int (hK : Continuous K) (hD : IntegrableOn D (Ioo 0 t)) :
    IntegrableOn (fun r => K (t-r) (D r)) (Ioo 0 t) := by
  have hc : Continuous (fun r => K (t-r)) := hK.comp (continuous_const.sub continuous_id)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn hc.continuousOn
  apply op_int hc.aestronglyMeasurable hD (C := C)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  exact hC r (Ioo_subset_Icc_self hr)

theorem frac_int {u : ℝ → E} (ha : 0 < α) (ht : 0 < t) (hu : Continuous u) :
    IntegrableOn (fun s => gammaWeight α s • u (t-s)) (Ioo 0 t) := by
  have hc : Continuous (fun s => u (t-s)) := hu.comp (continuous_const.sub continuous_id)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn hc.continuousOn
  have hi := gamma_integrable ha ht
  apply (hi.norm.mul_const C).mono' (hi.aestronglyMeasurable.smul hc.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  change ‖gammaWeight α s • u (t-s)‖ ≤ ‖gammaWeight α s‖ * C
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC s (Ioo_subset_Icc_self hs)) (norm_nonneg _)

theorem frac_apply (hK : Continuous K) (ha : 0 < α) (ht : 0 < t) (x : E) :
    fracI α (fun r => K r x) t = (fracI α K t) x := by
  rw [fracI,fracI,ContinuousLinearMap.integral_apply (frac_int ha ht hK)]
  rfl

#print axioms frac_apply

def triangleInput (K : ℝ → E →L[ℂ] E) (D : ℝ → E) (t α s r : ℝ) :=
  if s+r < t then gammaWeight α s • K (t-s-r) (D r) else 0

theorem triangle_int (hK : Continuous K) (hD : IntegrableOn D (Ioo 0 t))
    (ha : 0 < α) (ht : 0 < t) :
    Integrable (Function.uncurry (triangleInput K D t α))
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
  let S := {q : ℝ × ℝ | q.1+q.2 < t}
  let A := fun q : ℝ × ℝ => K (t-q.1-q.2)
  have hc : Continuous A := by unfold A; fun_prop
  have he : Function.uncurry (triangleInput K D t α) =
      S.indicator (fun q => A q (gammaWeight α q.1 • D q.2)) := by
    funext q
    by_cases h : q ∈ S
    · rw [indicator_of_mem h,map_smul]
      exact ite_eq_left h
    rw [indicator_of_notMem h]
    exact ite_eq_right h
  rw [he]
  apply Integrable.indicator _ (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -t) (b := t)).exists_bound_of_continuousOn hK.continuousOn
  refine op_int hc.aestronglyMeasurable ((gamma_integrable ha ht).smul_prod hD) (C := C) ?_
  have hh : ∀ᵐ q ∂(volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t)),
      q ∈ Set.Ioo 0 t ×ˢ Set.Ioo 0 t := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hh] with q hq
  obtain ⟨⟨u,v⟩,⟨x,y⟩⟩ := hq
  change 0 < q.1 at u
  change q.1 < t at v
  change 0 < q.2 at x
  change q.2 < t at y
  unfold A
  apply hC
  constructor <;> linarith

theorem triangle_first (K : ℝ → E →L[ℂ] E) (D : ℝ → E) (α : ℝ)
    (hs : s ∈ Ioo 0 t) :
    (∫ r in Ioo 0 t, triangleInput K D t α s r) =
      gammaWeight α s • duhamel K D (t-s) := by
  have he : triangleInput K D t α s =
      (Set.Iio (t-s)).indicator (fun r => gammaWeight α s • K (t-s-r) (D r)) := by
    funext r
    by_cases h : r < t-s
    · rw [indicator_of_mem (show r ∈ Set.Iio (t-s) from h)]
      exact ite_eq_left (by linarith)
    rw [indicator_of_notMem (show r ∉ Set.Iio (t-s) from h)]
    exact ite_eq_right (by linarith)
  rw [he,setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,
    min_eq_right (sub_le_self _ hs.1.le),integral_smul,duhamel]

theorem triangle_second (hK : Continuous K) (D : ℝ → E) (ha : 0 < α)
    (hr : r ∈ Ioo 0 t) :
    (∫ s in Ioo 0 t, triangleInput K D t α s r) =
      (fracI α K (t-r)) (D r) := by
  have he : (fun s => triangleInput K D t α s r) =
      (Set.Iio (t-r)).indicator (fun s => gammaWeight α s • K (t-r-s) (D r)) := by
    funext s
    by_cases h : s < t-r
    · rw [indicator_of_mem (show s ∈ Set.Iio (t-r) from h),triangleInput,
        ite_eq_left (by linarith : s+r < t),sub_right_comm]
    rw [indicator_of_notMem (show s ∉ Set.Iio (t-r) from h)]
    exact ite_eq_right (by linarith)
  rw [he,setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,
    min_eq_right (sub_le_self _ hr.1.le),← frac_apply hK ha (sub_pos.mpr hr.2)]
  rfl

theorem frac_duhamel (hK : Continuous K) (hD : IntegrableOn D (Ioo 0 t))
    (ha : 0 < α) (ht : 0 < t) :
    fracI α (duhamel K D) t = duhamel (fracI α K) D t := by
  refine Eq.trans ?_ ((integral_integral_swap (f := triangleInput K D t α)
    (triangle_int hK hD ha ht)).trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ioo (fun _ hs => (triangle_first K D α hs).symm)
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hr => triangle_second hK D ha hr)

#print axioms frac_duhamel

theorem duhamel_outer_int (hK : Continuous K) (hD : IntegrableOn D (Ioo 0 t))
    (ha : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun s => gammaWeight α s • duhamel K D (t-s)) (Ioo 0 t) := by
  have hi := (triangle_int hK hD ha ht).integral_prod_left
  exact IntegrableOn.congr_fun hi (fun _ hs => triangle_first K D α hs) measurableSet_Ioo

theorem duhamel_inner_int (hK : Continuous K) (hD : IntegrableOn D (Ioo 0 t))
    (ha : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun s => (fracI α K (t-s)) (D s)) (Ioo 0 t) := by
  have hi := (triangle_int hK hD ha ht).integral_prod_right
  exact IntegrableOn.congr_fun hi (fun _ hr => triangle_second hK D ha hr) measurableSet_Ioo

#print axioms duhamel_inner_int

end NonLocalLib.Application.H9Continue
