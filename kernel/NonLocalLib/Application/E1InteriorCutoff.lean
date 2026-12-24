module

public import NonLocalLib.Application.E1InteriorSupport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E1 · One-sided power test, nested cutoffs and scaled error integral

Theorem 1.1 and §4, Di Castro, Kuusi and Palatucci (2016).
The weak subsolution inequality is used in a single direction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1InteriorCutoff
open MeasureTheory Real Filter Set Metric NonLocalLib.Kernel E12Energy E1InteriorSupport
open Caccioppoli PowerTest TestSplit
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {B Ω : Set E} {u v φ : E → ℝ} {K A : E → E → ℝ}
    {p a σ Λ M g r t k : ℝ} {o : E}

def Subsolution (μ : Measure E) (B : Set E) (p a : ℝ) (K : E → E → ℝ) (u : E → ℝ) : Prop :=
  ∀ η, Space μ p a η → HasCompactSupport η → tsupport η ⊆ B → (∀ x, 0 ≤ η x) →
    (∫ z, test K (gradient p u) η z ∂μ.prod μ) ≤ 0

structure PreparedSub (μ : Measure E) (B : Set E) (p : ℝ) (u v φ : E → ℝ)
    (K A : E → E → ℝ) : Prop where
  rows : RowsFinite μ B p v φ A
  equation : pairing (μ.restrict B) (μ.restrict Bᶜ) K p u (multiplier p v φ) ≤ 0
  data : ∀ b, RowBound μ B p v φ A b →
    Data (μ.restrict B) (μ.restrict Bᶜ) p v φ K A b

theorem admissible (hB : IsOpen B) (hB' : μ B ≠ ⊤) (hi : B ⊆ Ω) (hp : 1 < p)
    (ha : 0 ≤ a) (hg : Integrable (gain p a) μ) (hu : Space μ p a u)
    (hw : Subsolution μ Ω p a K u) (hs : Shift u v t) (he : ∀ x y, |v x-v y| = |u x-u y|)
    (hk : Upper μ a Λ K) (hA : Upper μ a Λ A)
    (hc : Cut B φ M) (hf : HasCompactSupport φ) (ht : tsupport φ ⊆ B) :
    PreparedSub μ B p u v φ K A := by
  have hm := hB.measurableSet
  have hp' := zero_lt_one.trans hp
  have hr := res_int hm hB' hp' hu hs hc hg
  have hφ := product_space hp' hm hB' hu hs hc hr
  have hη : Space μ p a (multiplier p v φ) := product_space hp' hm hB' hu hs
    (hc.power hp) (res_int hm hB' hp' hu hs (hc.power hp) hg)
  have hz : tsupport (multiplier p v φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    apply subset_tsupport
    intro he
    apply hx
    change φ x = 0 at he
    rw [multiplier,he,zero_rpow hp'.ne',mul_zero]
  have hcomp : HasCompactSupport (multiplier p v φ) :=
    IsCompact.of_isClosed_subset hf (isClosed_tsupport _) hz
  have hn (x : E) : 0 ≤ multiplier p v φ x := mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)
  refine ⟨tail_rows hB hp ha hu hs hg hA hf ht,?_,?_⟩
  · rw [pairing,Measure.restrict_add_restrict_compl hm]
    exact hw _ hη hcomp (hz.trans (ht.trans hi)) hn
  · intro b hb
    refine ⟨hc.pos,?_,hk.pos,?_,?_,?_,hη.local_l1 hp hB',
      outside_int hm hp hs.meas hc hr hA,hb⟩
    · filter_upwards [ae_restrict_mem hm.compl] with x hx
      exact hc.support x hx
    · rw [Measure.restrict_add_restrict_compl hm]
      exact test_int hp hu hη hk hs.meas he
    · rw [Measure.prod_restrict]
      exact (energy_int hφ hk).restrict
    · rw [Measure.prod_restrict]
      exact (error_int hs.meas hc.meas hr hA).restrict


/-- A piecewise affine radial cutoff. The test class is the compactly
supported fractional Sobolev class. Differentiability is not required. -/
def hat (o : E) (r g : ℝ) (x : E) : ℝ := min (max ((r - g - dist x o) / g) 0) 1

structure Ramp (o : E) (r g : ℝ) (φ : E → ℝ) : Prop where
  pos : ∀ x, 0 ≤ φ x
  top : ∀ x, φ x ≤ 1
  inner : ∀ x ∈ ball o (r-2*g), φ x = 1
  innerGap : ∀ x, φ x ≠ 0 → closedBall x g ⊆ ball o r
  control : ∀ x y, |φ x - φ y| ≤ min (‖x-y‖ / g) 1
  cut : Cut (ball o r) φ (max g⁻¹ 1)
  compact : HasCompactSupport φ
  inside : tsupport φ ⊆ ball o r

theorem ramp (o : E) (r : ℝ) (hg : 0 < g) : Ramp o r g (hat o r g) := by
  let D := fun x => (r - g - dist x o) / g
  let ψ := hat o r g
  have hm : Continuous ψ := by unfold ψ hat; fun_prop
  have hn (x : E) : 0 ≤ ψ x := le_min (le_max_right _ _) zero_le_one
  have ht (x : E) : ψ x ≤ 1 := min_le_right _ _
  have hlt (x : E) (hx : ψ x ≠ 0) : dist x o < r-g := by
    by_contra! hh
    have hd : D x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hg.le
    exact hx (by change min (max (D x) 0) 1 = 0; rw [max_eq_right hd,min_eq_left zero_le_one])
  have hs : tsupport ψ ⊆ closedBall o (r-g) :=
    closure_minimal (fun x hx => mem_closedBall.mpr (hlt x hx).le) isClosed_closedBall
  have hi := hs.trans (closedBall_subset_ball (sub_lt_self r hg))
  have ho (x y : E) : |ψ x-ψ y| ≤ min (‖x-y‖ / g) 1 := by
    apply le_min
    · have h₁ : |ψ x-ψ y| ≤ |max (D x) 0 - max (D y) 0| := by
        simpa only [ψ,hat,D,sub_self,abs_zero,
          max_eq_left (abs_nonneg (max ((r-g-dist x o)/g) 0 - max ((r-g-dist y o)/g) 0))] using
          abs_min_sub_min_le_max (max (D x) 0) 1 (max (D y) 0) 1
      apply (h₁.trans (abs_max_sub_max_le_abs _ _ _)).trans
      rw [show D x-D y = (dist y o-dist x o)/g by unfold D; ring,
        abs_div,abs_of_pos hg,abs_sub_comm (dist y o),← dist_eq_norm]
      exact div_le_div_of_nonneg_right (abs_dist_sub_le x y o) hg.le
    · rw [abs_sub_le_iff]
      constructor <;> linarith only [ht x,ht y,hn x,hn y]
  refine ⟨hn,ht,?_,?_,ho,?_,IsCompact.of_isClosed_subset
    (isCompact_closedBall o (r-g)) (isClosed_tsupport _) hs,hi⟩
  · intro x hx
    have hd : 1 ≤ D x := (one_le_div hg).mpr (by linarith only [mem_ball.mp hx])
    exact min_eq_right (hd.trans (le_max_left _ _))
  · intro x hx y hy
    exact mem_ball.mpr ((dist_triangle y x o).trans_lt
      (by linarith only [mem_closedBall.mp hy,hlt x hx]))
  · refine ⟨zero_le_one.trans (le_max_right _ _),hm.measurable,hn,
      fun x => (ht x).trans (le_max_right _ _),?_,?_⟩
    · intro x hx
      by_contra he
      exact hx (hi (subset_tsupport ψ he))
    · intro x y
      apply (ho x y).trans
      rcases le_total ‖x-y‖ 1 with h|h
      · rw [min_eq_left h]
        apply le_trans (min_le_left _ _)
        rw [div_eq_mul_inv,mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · rw [min_eq_right h,mul_one]
        exact (min_le_right _ _).trans (le_max_right _ _)

def trunc (p k : ℝ) (u : E → ℝ) (x : E) := clip (u x-k)^p

def moment (μ : Measure E) (B : Set E) (p k : ℝ) (u : E → ℝ) :=
  ∫ x in B, trunc p k u x ∂μ

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] in
theorem trunc_pos (p k : ℝ) (u : E → ℝ) (x : E) : 0 ≤ trunc p k u x :=
  rpow_nonneg (nonneg _) _

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] in
theorem trunc_mono (hp : 0 < p) (hk : k ≤ t) (u : E → ℝ) (x : E) :
    trunc p t u x ≤ trunc p k u x :=
  rpow_le_rpow (nonneg _) (max_le_max (sub_le_sub_left hk _) le_rfl) hp.le

omit [μ.IsAddHaarMeasure] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem trunc_int (hp : 0 < p) (hu : Space μ p a u) (hk : 0 ≤ k) :
    Integrable (trunc p k u) μ := by
  have hm := hu.measurable
  have h : Measurable (trunc p k u) := by unfold trunc clip; fun_prop
  refine hu.finite.mono' h.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (trunc_pos _ _ _ _)]
  exact rpow_le_rpow (nonneg _) (max_le ((sub_le_self _ hk).trans (le_abs_self _))
    (abs_nonneg _)) hp.le

omit [μ.IsAddHaarMeasure] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem moment_le (hp : 0 < p) (hu : Space μ p a u) (hk : 0 ≤ k)
    (ht : k ≤ t) {D : Set E} (hin : D ⊆ B) :
    moment μ D p t u ≤ moment μ B p k u := by
  apply (integral_mono (trunc_int hp hu (hk.trans ht)).restrict
    (trunc_int hp hu hk).restrict (trunc_mono hp ht u)).trans
  exact setIntegral_mono_set (trunc_int hp hu hk).integrableOn
    (Eventually.of_forall (trunc_pos _ _ _)) (Eventually.of_forall hin)

def scaled (p a g : ℝ) (x : E) := radial a x * min (‖x‖ / g) 1 ^ p

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] in
theorem scaled_nonneg (p a : ℝ) (hg : 0 < g) (x : E) : 0 ≤ scaled p a g x :=
  mul_nonneg (rad_nn _ _) (rpow_nonneg
    (le_min (div_nonneg (norm_nonneg _) hg.le) zero_le_one) _)

theorem scale_gain (hg : 0 < g) (hi : Integrable (gain p (dim E+σ)) μ) :
    Integrable (scaled p (dim E+σ) g) μ ∧
    (∫ h, scaled p (dim E+σ) g h ∂μ) = g^(-σ) * (∫ h, gain p (dim E+σ) h ∂μ) := by
  let d := dim E+σ
  have he : (scaled p d g : E → ℝ) = fun h => g^(-d) * gain p d (g⁻¹ • h) := by
    funext h
    have hr : radial d h = g^(-d) * radial d (g⁻¹ • h) := by
      have hn := norm_smul g (g⁻¹ • h)
      rw [smul_inv_smul₀ hg.ne',Real.norm_eq_abs,abs_of_pos hg] at hn
      unfold radial
      rw [hn,mul_rpow hg.le (norm_nonneg _)]
    change radial d h * _ = _
    rw [hr,gain,mul_assoc,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg),
      mul_comm g⁻¹,← div_eq_mul_inv]
  constructor
  · rw [he]
    exact (hi.comp_smul (inv_ne_zero hg.ne')).const_mul _
  · rw [he,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg μ _ hg.le,
      smul_eq_mul,← rpow_natCast,← mul_assoc,← rpow_add hg,
      show -d + (Module.finrank ℝ E:ℝ) = -σ by unfold d dim; ring]

theorem scaled_pair (hg : 0 < g) (B : Set E) (hu : Space μ p a u)
    (hp : 0 < p) (hk : 0 ≤ k) (hi : Integrable (scaled p a g) μ) :
    let ν := μ.restrict B
    let F := fun z : E × E =>
      scaled p a g (z.1-z.2) * (trunc p k u z.1 + trunc p k u z.2)
    Integrable F (ν.prod ν) ∧
      (∫ z, F z ∂ν.prod ν) ≤ 2 * (∫ h, scaled p a g h ∂μ) * moment μ B p k u := by
  let ν := μ.restrict B
  let w := trunc p k u
  let F := fun z : E × E => scaled p a g (z.1-z.2) * w z.1
  have hw : Integrable w ν := (trunc_int hp hu hk).restrict
  have hm : Measurable F := by
    have := hu.measurable
    unfold F w trunc clip scaled radial
    fun_prop
  have h₁ : Integrable F (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun x => (hi.comp_sub_left x).mul_const (w x),?_⟩
    have he : (fun x => ∫ y, ‖F (x,y)‖ ∂μ) =
        fun x => (∫ z, ‖scaled p a g z‖ ∂μ) * ‖w x‖ := by
      funext x
      simp only [F,norm_mul,integral_mul_const]
      rw [integral_sub_left_eq_self (fun z => ‖scaled p a g z‖) μ x]
    rw [he]
    exact hw.norm.const_mul _
  have hν : ν.prod ν = (ν.prod μ).restrict (univ ×ˢ B) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have h₂ : Integrable F (ν.prod ν) := by
    rw [hν]
    exact h₁.restrict
  have hb : (∫ z, F z ∂ν.prod ν) ≤ (∫ z, F z ∂ν.prod μ) := by
    rw [hν]
    exact setIntegral_le_integral h₁ (Eventually.of_forall fun z =>
      mul_nonneg (scaled_nonneg _ _ hg _) (trunc_pos _ _ _ _))
  have he : (∫ z, F z ∂ν.prod μ) = (∫ h, scaled p a g h ∂μ) * moment μ B p k u := by
    rw [integral_prod _ h₁]
    simp only [F,integral_mul_const,integral_sub_left_eq_self,integral_const_mul]
    rfl
  have h₃ : Integrable (F ∘ Prod.swap) (ν.prod ν) := h₂.swap
  have heq : (fun z : E × E => scaled p a g (z.1-z.2) * (w z.1 + w z.2)) =
      F + (F ∘ Prod.swap) := by
    funext z
    simp only [F,scaled,radial,Pi.add_apply,Function.comp_apply,Prod.fst_swap,Prod.snd_swap]
    rw [norm_sub_rev z.2 z.1,mul_add]
  change Integrable (fun z : E × E => scaled p a g (z.1-z.2) * (w z.1+w z.2)) (ν.prod ν) ∧
    (∫ z, scaled p a g (z.1-z.2) * (w z.1+w z.2) ∂ν.prod ν) ≤ _
  rw [heq]
  refine ⟨h₂.add h₃,?_⟩
  rw [Pi.add_def,integral_add h₂ h₃]
  have hs : (∫ z, (F ∘ Prod.swap) z ∂ν.prod ν) = ∫ z, F z ∂ν.prod ν :=
    integral_prod_swap F
  rw [hs]
  linarith only [hb,he]

end NonLocalLib.Application.E1InteriorCutoff
