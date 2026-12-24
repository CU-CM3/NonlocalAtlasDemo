module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Derivative NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Layers

variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}
  {φ : Space n → Space n} {D : VectorMeasure (Space n) (Space n)}

/-- Mean zero of the fractional divergence, including the Fubini
justification for a singular trace. -/
theorem meanZero [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    StronglyMeasurable (div s φ) ∧ (∫ x, div s φ x) = 0 := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨B,hB⟩ := ((hc.isCompact_range hd.continuous).image continuous_norm).bddAbove
  have hb : ∀ x, ‖φ x‖ ≤ B := fun x => hB ⟨φ x,⟨x,rfl⟩,rfl⟩
  let c := normalization n s
  let d := fun z : Space n => majorant (Module.finrank ℝ (Space n)) c s L B ‖z‖
  have hi : Integrable d := majorant_integrable hs hs' _ _ _
  have hdom := majorizes (normalization_pos n hs hs').le hs hl hb
  have hm := hd.continuous.stronglyMeasurable
  have hk := measurable_kernel (E := Space n) c s
  let T := Function.uncurry (trace (kernel c s) φ)
  have ht : StronglyMeasurable T :=
    ((hm.comp_measurable (measurable_fst.add measurable_snd)).sub
      (hm.comp_measurable measurable_fst)).inner (hk.comp_measurable measurable_snd)
  have he (x z : Space n) : ‖T (x,z)‖ ≤ d z :=
    (norm_inner_le_norm _ _).trans (hdom x z)
  have hnn (z) : 0 ≤ d z := (norm_nonneg _).trans (he 0 z)
  refine ⟨ht.integral_prod_right,?_⟩
  have hi' : Integrable T (volume.prod volume) := by
    let χ := (tsupport φ).indicator (fun _ => (1:ℝ))
    have hχ : Integrable χ := (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const hc.measure_lt_top.ne)
    have hf := hχ.mul_prod hi
    have hg := (measurePreserving_add_prod volume volume).integrable_comp_of_integrable hf
    apply (hf.add hg).mono' ht.aestronglyMeasurable
    filter_upwards with p
    obtain ⟨x,z⟩ := p
    change ‖T (x,z)‖ ≤ χ x * d z + χ (x+z) * d z
    by_cases h : x ∈ tsupport φ
    · rw [show χ x = 1 from indicator_of_mem h _,one_mul]
      refine (he _ _).trans (le_add_of_nonneg_right (mul_nonneg ?_ (hnn _)))
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [show χ x = 0 from indicator_of_notMem h _,zero_mul,zero_add]
    by_cases h' : x+z ∈ tsupport φ
    · rw [show χ (x+z) = 1 from indicator_of_mem h' _,one_mul]
      exact he _ _
    simp [χ,T,trace,h',image_eq_zero_of_notMem_tsupport h,image_eq_zero_of_notMem_tsupport h']
  unfold div divergence
  rw [integral_integral_swap hi']
  have he' (z : Space n) : (∫ x, trace (kernel (normalization n s) s) φ x z) = 0 := by
    let g := fun x => ⟪φ x,kernel (normalization n s) s z⟫
    have hg : Integrable g := (hd.continuous.integrable_of_hasCompactSupport hc).inner_const _
    simp only [trace,inner_sub_left]
    exact (integral_sub (hg.comp_add_right z) hg).trans
      (sub_eq_zero.mpr (integral_add_right_eq_self g z))
  change (∫ z, ∫ x, trace (kernel (normalization n s) s) φ x z) = 0
  simp only [he',integral_zero]

#print axioms meanZero

def above (f : Space n → ℝ) (t : ℝ) := charField {x | t < f x}

def delta (y t : ℝ) := (Iio y).indicator (fun _ => (1:ℝ)) t -
  (Iio (0:ℝ)).indicator (fun _ => (1:ℝ)) t

theorem deltaValues (y a : ℝ) :
    Integrable (fun t => delta y t * a) ∧
    (∫ t, ‖delta y t * a‖) = ‖y*a‖ ∧ (∫ t, delta y t * a) = y*a := by
  have h (u v : ℝ) (hu : u ≤ v) (b : ℝ) :
      Integrable ((Ico u v).indicator (fun _ => b)) ∧
      (∫ t, ‖(Ico u v).indicator (fun _ => b) t‖) = (v-u) * ‖b‖ ∧
      (∫ t, (Ico u v).indicator (fun _ => b) t) = (v-u) * b := by
    refine ⟨(integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by rw [Real.volume_Ico]; finiteness)),?_⟩
    simp only [norm_indicator_eq_indicator_norm,integral_indicator measurableSet_Ico,
      setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
    simp
  rcases le_total 0 y with hy|hy
  · have h' : (fun t => delta y t * a) = (Ico 0 y).indicator (fun _ => a) := by
      ext t
      simp only [delta,indicator,mem_Iio,mem_Ico]
      by_cases hp : t < 0
      · simp [hp,hp.trans_le hy]
      · simp [hp,le_of_not_gt hp]
    simpa only [← h',norm_mul,Real.norm_of_nonneg hy,sub_zero] using h 0 y hy a
  · have h' : (fun t => delta y t * a) = (Ico y 0).indicator (fun _ => -a) := by
      ext t
      simp only [delta,indicator,mem_Iio,mem_Ico]
      by_cases hp : t < y
      · simp [hp,hp.trans_le hy]
      · simp [hp,le_of_not_gt hp]; split <;> simp
    simpa only [← h',norm_neg,zero_sub,neg_mul, mul_neg,neg_neg,norm_mul,
      Real.norm_of_nonpos hy] using h y 0 hy (-a)

theorem layersBorel [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hm : Measurable f)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => action s (above f t) φ) ∧
    action s f φ = ∫ t, action s (above f t) φ := by
  obtain ⟨hm',hzero⟩ := meanZero hs hs' hd hc
  have hi := (divergenceBounds hs hs' hd hc).1
  let F := fun (x : Space n) (t : ℝ) => delta (f x) t * div s φ x
  have hs₁ : MeasurableSet {p : Space n × ℝ | p.2 < f p.1} :=
    measurableSet_lt measurable_snd (hm.comp measurable_fst)
  have hs₂ : MeasurableSet {p : Space n × ℝ | p.2 < 0} :=
    measurableSet_lt measurable_snd measurable_const
  have hmF : StronglyMeasurable (Function.uncurry F) :=
    ((stronglyMeasurable_const.indicator hs₁).sub
      (stronglyMeasurable_const.indicator hs₂)).mul (hm'.comp_measurable measurable_fst)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff hmF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (deltaValues (f x) (div s φ x)).1,?_⟩
    apply (traceControl hs hs' hd hc hf).2.norm.congr
    exact ae_of_all _ fun x => (deltaValues (f x) (div s φ x)).2.1.symm
  have he (t : ℝ) : (∫ x, F x t) = -action s (above f t) φ := by
    let b := (Iio (0:ℝ)).indicator (fun _ => (1:ℝ)) t
    have hx : (fun x => F x t) = fun x => above f t x * div s φ x - b * div s φ x := by
      ext x
      simp only [F,b,delta,above,charField,indicator,mem_ofPred_eq,mem_Iio,sub_mul]
    have hq : Integrable (fun x => above f t x * div s φ x) := by
      apply (hi.indicator (measurableSet_lt (measurable_const (a:=t)) hm)).congr
      filter_upwards with x
      by_cases h : t < f x <;> simp [above,charField,h]
    rw [hx,integral_sub hq (hi.const_mul b),integral_const_mul,hzero,mul_zero,sub_zero]
    simp [action]
  have h1 : Integrable (fun t => ∫ x, F x t) := hF.integral_prod_right
  simp only [he] at h1
  refine ⟨by simpa using h1.neg,?_⟩
  have h2 := integral_integral_swap hF
  have hx (x) : (∫ t, F x t) = f x * div s φ x := (deltaValues _ _).2.2
  simp only [hx,he,integral_neg] at h2
  exact neg_eq_iff_eq_neg.mpr h2

/-- Signed layer cake for arbitrary L¹ inputs. In particular the
unbounded superlevel sets at negative heights present no problem. -/
theorem layers [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => action s (above f t) φ) ∧
    action s f φ = ∫ t, action s (above f t) φ := by
  let g := hf.1.mk f
  have h : f =ᵐ[volume] g := hf.1.ae_eq_mk
  have hg : Measurable g := hf.1.stronglyMeasurable_mk.measurable
  have he {u w : Space n → ℝ} (hw : u =ᵐ[volume] w) : action s u φ = action s w φ := by
    unfold action
    congr 1
    exact integral_congr_ae (hw.mul (EventuallyEq.refl _ _))
  have he' (t : ℝ) : action s (above f t) φ = action s (above g t) φ := by
    apply he
    filter_upwards [h] with x hx
    simp only [above,charField,indicator,mem_ofPred_eq,hx]
  simp only [he',he h]
  exact layersBorel hs hs' (hf.congr h) hg hd hc

#print axioms layers

def smoothValue (s : ℝ) (f : Space n → ℝ) (u : Space n → ℝ) : Space n :=
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  ∑ i, action s f (fun x => u x • b i) • b i

theorem smoothValueLayers [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    {u : Space n → ℝ} (hd : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun t => smoothValue s (above f t) u) ∧
      smoothValue s f u = ∫ t, smoothValue s (above f t) u := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let φ := fun i x => u x • b i
  have h (i) := layers hs hs' hf (φ:=φ i) (hd.smul contDiff_const) hc.smul_right
  have hi (i) := (h i).1.smul_const (b i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold smoothValue
  dsimp only
  rw [integral_finsetSum _ fun i _ => hi i]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_const]
  exact congrArg (fun a : ℝ => a • b i) (h i).2

theorem scalarValue {u : Space n → ℝ} (hd : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hb : ∀ x, u x ∈ Icc 0 1) {μ : Measure (Space n)} {v : Space n → Space n}
    (hv : represents s f μ v) :
    Integrable (fun x => u x • v x) μ ∧
      smoothValue s f u = ∫ x, u x • v x ∂μ := by
  have hi : Integrable (fun x => u x • v x) μ := by
    refine hv.1.mono (hd.continuous.aestronglyMeasurable.smul hv.1.1) ?_
    filter_upwards with x
    rw [norm_smul,Real.norm_of_nonneg (hb x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x).2
  refine ⟨hi,?_⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h (i) : action s f (fun x => u x • b i) = ⟪b i, ∫ x, u x • v x ∂μ⟫ := by
    rw [action,hv.2 (fun x => u x • b i) (hd.smul contDiff_const) hc.smul_right,neg_neg,← integral_inner hi]
    simp only [real_inner_smul_left,real_inner_smul_right]
  change (∑ i, action s f (fun x => u x • b i) • b i) = _
  simp only [h]
  exact b.sum_repr' _

theorem openCutoff {U : Set (Space n)} (hU : IsOpen U) :
    ∃ u : ℕ → Space n → ℝ, (∀ k, ContDiff ℝ ∞ (u k)) ∧
      (∀ k, HasCompactSupport (u k)) ∧ (∀ k x, u k x ∈ Icc 0 1) ∧
      ∀ x, Tendsto (fun k => u k x) atTop (𝓝 (charField U x)) := by
  obtain ⟨g,hg,hd,hb⟩ := hU.exists_contDiff_support_eq (n:=⊤)
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  let K := fun k : ℕ => Metric.closedBall (0:Space n) k ∩ {x | δ k ≤ g x}
  have hK (k) : IsCompact (K k) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hd.continuous)
  have hU' (k) : K k ⊆ U := by
    intro x hx
    rw [← hg]
    exact ((show 0 < δ k by unfold δ; positivity).trans_le hx.2).ne'
  have hs (k) : ∃ u : Space n → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      (∀ x, u x ∈ Icc 0 1) ∧ (∀ x ∈ K k, u x = 1) ∧ Function.support u ⊆ U := by
    obtain ⟨V,hV,h₁,h₂,hc⟩ := exists_open_between_and_isCompact_closure (hK k) hU (hU' k)
    obtain ⟨u,hd',hb',hu,he⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n:=⊤) hV (hK k).isClosed h₁
    exact ⟨u,hd',by unfold HasCompactSupport tsupport; rw [hu]; exact hc,
      fun x => hb' (mem_range_self x),fun x => (he x).mp,
      hu.subset.trans (subset_closure.trans h₂)⟩
  choose u hd' hc' hb' he hu using hs
  refine ⟨u,hd',hc',hb',?_⟩
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ U
  · have hp : 0 < g x :=
      lt_of_le_of_ne (hb (mem_range_self x)).1
        (Ne.symm (show g x ≠ 0 by exact (hg.symm.subset hx)))
    have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (gt_mem_nhds hp),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (dist x 0))]
      with k hk hk'
    exact (indicator_of_mem hx _).trans (he k x ⟨Metric.mem_closedBall.mpr hk',hk.le⟩).symm
  · filter_upwards with k
    have hz : u k x = 0 := not_not.mp fun h => hx (hu k h)
    simp [charField,hx,hz]

#print axioms openCutoff

end Layers

end NonLocalLib.Application.C10
