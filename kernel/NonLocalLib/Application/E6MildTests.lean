module

public import NonLocalLib.Application.E6Mild
public import NonLocalLib.Application.E6Conservation
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# E6 · General space-time tests for the very weak limit

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
Theorem 8.4, PDF p. 28. SHA256
0e97ec416a842660760f7e0d31aa751537ec9835ac9c6c57074ed279eea639b1.

The bounded-data generation theorem and the bounded-data version of
(8.8) are explicit upstream inputs. No regularity or energy estimate
on the unbounded-data solution is assumed. The test is a general
compactly supported space-time function, not a finite tensor sum.
The constant c is half the principal-value normalization in (1.3).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6MildTests
open MeasureTheory Filter Set Topology Real Module
open NonLocalLib.Kernel.ContractiveExtension E12Energy E6Conservation E6Mild
open scoped NNReal ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × E → ℝ} {a c σ m : ℝ}

def slice (φ : ℝ × E → ℝ) (t : ℝ) (x : E) := φ (t,x)
def dt (φ : ℝ × E → ℝ) (t : ℝ) (x : E) := fderiv ℝ φ (t,x) (1,0)

/-- Uniform second-difference bound for all time slices at once. -/
theorem second_all (hc : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t x h, |second (slice φ t) x h| ≤
      M * (min ‖h‖ 1) ^ (2:ℝ) := by
  obtain ⟨L,hL⟩ := hc.continuous.bounded_above_of_compact_support hk
  let D := |L| + 1
  have hD : 0 < D := by unfold D; positivity
  let ψ := fun z => φ z / D
  have hc' : ContDiff ℝ 2 ψ := hc.div_const D
  have hk' : HasCompactSupport ψ := by
    refine IsCompact.of_isClosed_subset hk (isClosed_tsupport ψ) ?_
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    apply subset_tsupport
    intro he
    apply hz
    change φ z = 0 at he
    rw [show ψ z = φ z / D by rfl,he,zero_div]
  have hψ (z : ℝ × E) : |ψ z| ≤ 1 := by
    rw [show ψ z = φ z / D by rfl,abs_div,abs_of_pos hD,div_le_iff₀ hD,
      ← Real.norm_eq_abs]
    unfold D
    linarith only [hL z,le_abs_self L]
  obtain ⟨M,hM,hB⟩ := second_bound hc' hk' hψ
  refine ⟨M*D,mul_nonneg hM hD.le,?_⟩
  intro t x h
  have h₁ := hB (t,x) (0,h)
  have he : second ψ (t,x) (0,h) = second (slice φ t) x h / D := by
    simp only [second,ψ,slice,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero]
    ring
  rw [he,abs_div,abs_of_pos hD,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _),
    div_le_iff₀ hD] at h₁
  exact h₁.trans_eq (by ring)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
theorem time_profile (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ) :
    ∃ M, ∀ t, Profile μ (dt φ t) M := by
  let d := fderiv ℝ φ
  have hd : Continuous d :=
    (show ContDiff ℝ 1 d from hc.fderiv_right (by norm_num)).continuous
  have hs : HasCompactSupport d := hk.fderiv ℝ
  obtain ⟨D,hD⟩ := hd.bounded_above_of_compact_support hs
  let S := Prod.snd '' tsupport d
  have hS : IsCompact S := IsCompact.image hs continuous_snd
  let χ := S.indicator (fun _ : E => |D|)
  have hχ : Integrable χ μ :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  let L := ∫ x, χ x ∂μ
  refine ⟨max |D| L,?_⟩
  intro t
  have hb (x : E) : |dt φ t x| ≤ |D| := by
    rw [dt,← Real.norm_eq_abs]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [Prod.norm_mk,norm_one,norm_zero,max_eq_left zero_le_one,mul_one]
    exact (hD (t,x)).trans (le_abs_self _)
  have hle (x : E) : |dt φ t x| ≤ χ x := by
    by_cases hx : x ∈ S
    · rw [show χ x = |D| from indicator_of_mem hx _]
      exact hb x
    have hz : (t,x) ∉ tsupport d := fun h => hx ⟨(t,x),h,rfl⟩
    change |d (t,x) (1,0)| ≤ S.indicator (fun _ : E => |D|) x
    rw [image_eq_zero_of_notMem_tsupport hz,indicator_of_notMem hx]
    simp
  have hc' : Continuous (dt φ t) :=
    (hd.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hi : Integrable (dt φ t) μ :=
    hχ.mono' hc'.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hle x)
  exact ⟨(abs_nonneg _).trans (le_max_left _ _),hi,
    fun x => (hb x).trans (le_max_left _ _),
    (integral_mono hi.abs hχ hle).trans (le_max_right _ _)⟩

def spatial (μ : Measure E) (a c : ℝ) (φ : ℝ × E → ℝ) (t : ℝ) :=
  E6Conservation.image μ a c (slice φ t)

/-- The L¹ norm uses the projection of the compact support and its two
translations. The uniform norm uses only the bounded second difference. -/
theorem space_profile (hc : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ)
    (hg : Integrable (gain 2 a) μ) (c : ℝ) :
    ∃ M, ∀ t, Profile μ (spatial μ a c φ t) M := by
  obtain ⟨M,hM,hB⟩ := second_all hc hk
  let g := fun h : E => M * gain 2 a h
  have hg' : Integrable g μ := hg.const_mul M
  have hn (h : E) : 0 ≤ g h := mul_nonneg hM (gain_pos _ _ _)
  let S := Prod.snd '' tsupport φ
  have hS : IsCompact S := IsCompact.image hk continuous_snd
  let χ := S.indicator (fun _ : E => (1:ℝ))
  have hχ : Integrable χ μ :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  have hχ' (x : E) : 0 ≤ χ x := indicator_nonneg (fun _ _ => zero_le_one) _
  let W := ∫ x, χ x ∂μ
  let L := |c| * (∫ h, g h ∂μ)
  let K := |c| * (∫ h, g h * (W+W+W) ∂μ)
  have hL : 0 ≤ L := mul_nonneg (abs_nonneg c) (integral_nonneg hn)
  refine ⟨max L K,?_⟩
  intro t
  let F := fun z : E × E => radial a z.1 * second (slice φ t) z.2 z.1
  have hm : Measurable (slice φ t) :=
    hc.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable F := by
    unfold F second radial
    fun_prop
  have hle (x h : E) : ‖F (h,x)‖ ≤ g h := by
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (rad_nn _ _)]
    apply (mul_le_mul_of_nonneg_left (hB t x h) (rad_nn a h)).trans
    unfold g gain
    exact le_of_eq (by ring)
  have hh (x : E) (hx : slice φ t x ≠ 0) : χ x = 1 :=
    indicator_of_mem (show x ∈ S from ⟨(t,x),subset_tsupport φ hx,rfl⟩) _
  have hsup (h x : E) : ‖F (h,x)‖ ≤ g h * (χ x + χ (x+h) + χ (x-h)) := by
    by_cases hz : slice φ t x = 0 ∧ slice φ t (x+h) = 0 ∧ slice φ t (x-h) = 0
    · simp only [F,second,hz.1,hz.2.1,hz.2.2,mul_zero,sub_zero,norm_zero]
      exact mul_nonneg (hn h) (add_nonneg (add_nonneg (hχ' _) (hχ' _)) (hχ' _))
    apply (hle x h).trans
    apply le_mul_of_one_le_right (hn h)
    have hh' : slice φ t x ≠ 0 ∨ slice φ t (x+h) ≠ 0 ∨ slice φ t (x-h) ≠ 0 := by tauto
    rcases hh' with ht|ht|ht <;> linarith [hh _ ht,hχ' x,hχ' (x+h),hχ' (x-h)]
  have hm' (h : E) : Integrable (fun x => g h * (χ x + χ (x+h) + χ (x-h))) μ :=
    ((hχ.add (hχ.comp_add_right h)).add (hχ.comp_sub_right h)).const_mul _
  have hi (h : E) : Integrable (fun x => F (h,x)) μ :=
    (hm' h).mono' (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hsup h))
  have hr (h : E) : (∫ x, ‖F (h,x)‖ ∂μ) ≤ g h * (W+W+W) := by
    apply (integral_mono (hi h).norm (hm' h) (hsup h)).trans
    have ha : Integrable (fun x => χ x + χ (x+h)) μ := hχ.add (hχ.comp_add_right h)
    rw [integral_const_mul,integral_add ha (hχ.comp_sub_right h),
      integral_add hχ (hχ.comp_add_right h),integral_add_right_eq_self,integral_sub_right_eq_self]
  have hv : Integrable F (μ.prod μ) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨Eventually.of_forall hi,?_⟩
    refine (hg'.mul_const (W+W+W)).mono'
      hF.norm.aestronglyMeasurable.integral_prod_right' ?_
    refine Eventually.of_forall fun h => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hr h
  have hf : Integrable (spatial μ a c φ t) μ := hv.integral_prod_right.const_mul c
  refine ⟨hL.trans (le_max_left _ _),hf,?_,?_⟩
  · intro x
    apply le_trans _ (le_max_left _ _)
    rw [spatial,E6Conservation.image,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hx : Integrable (fun h => F (h,x)) μ :=
      hg'.mono' (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Eventually.of_forall (hle x))
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hx.norm hg' (hle x))
  · apply le_trans _ (le_max_right _ _)
    have hb (x : E) : |spatial μ a c φ t x| ≤ |c| * ∫ h, ‖F (h,x)‖ ∂μ := by
      rw [spatial,E6Conservation.image,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    apply (integral_mono hf.abs (hv.norm.integral_prod_right.const_mul |c|) hb).trans
    rw [integral_const_mul,← integral_prod_symm _ hv.norm,integral_prod _ hv.norm]
    exact mul_le_mul_of_nonneg_left
      (integral_mono hv.norm.integral_prod_left (hg'.mul_const _) hr) (abs_nonneg _)

/-- The jump form uses the same half-normalization as the symmetric
second difference in the test operator. -/
def jumps (μ : Measure E) (σ c : ℝ) :=
  (μ.prod μ).withDensity (fun z =>
    ENNReal.ofReal (c * radial (exponent E σ) (z.1-z.2)))

def VeryWeak (μ : Measure E) (σ c m : ℝ) (U : ℝ≥0 → Lp ℝ 1 μ) : Prop :=
  ∀ R > (0:ℝ), ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo (0:ℝ) R ×ˢ univ →
    Equation μ (volume.restrict (Ioc 0 R)) m (dt φ)
      (spatial μ (exponent E σ) c φ) Real.toNNReal U

/-- Uniqueness is in the mild class. The very weak identity is an
additional conclusion for that unique path, without a claim of uniqueness
among paths satisfying the weak identity alone. -/
theorem existence [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hm1 : m ≤ 1)
    {T : Flow (bounded μ)} {J : Resolver μ}
    (hT : BoundedFlow (jumps μ σ c) m J T)
    (hV : ∀ v, VeryWeak μ σ c m (fun t => (T.run t v).val))
    (f : Lp ℝ 1 μ) :
    ∃ U, Mild J f U ∧ VeryWeak μ σ c m U ∧ ∀ V, Mild J f V → V = U := by
  have hu := hT.mild hm f
  refine ⟨fun t => T.evolve t f,hu,?_,fun V hv => hv.unique hu⟩
  intro R hR φ hc hk hs
  have h₂ : ContDiff ℝ 2 φ := hc.of_le (by norm_num)
  have hg : Integrable (gain 2 (exponent E σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ.1) (add_lt_add_right hσ.2 _)
  obtain ⟨L,hL⟩ := time_profile μ h₂ hk
  obtain ⟨K,hK⟩ := space_profile h₂ hk hg c
  exact transfer (T := T) hm hm1 hL hK Real.toNNReal
    (fun v => hV v R hR φ hc hk hs) f

/-- The stated subcritical and critical parameter range implies m ≤ 1.
The preceding transfer argument covers the entire interval 0 < m ≤ 1. -/
theorem mild [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hcrit : m ≤ max ((finrank ℝ E:ℝ)-σ) 0 / (finrank ℝ E:ℝ))
    {T : Flow (bounded μ)} {J : Resolver μ}
    (hT : BoundedFlow (jumps μ σ c) m J T)
    (hV : ∀ v, VeryWeak μ σ c m (fun t => (T.run t v).val))
    (f : Lp ℝ 1 μ) :
    ∃ U, Mild J f U ∧ VeryWeak μ σ c m U ∧ ∀ V, Mild J f V → V = U := by
  have hn : 0 < (finrank ℝ E:ℝ) := by
    exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  exact existence hσ hm (hcrit.trans ((div_le_one hn).mpr
    (max_le (sub_le_self _ hσ.1.le) hn.le))) hT hV f

#print axioms mild

end NonLocalLib.Application.E6MildTests
