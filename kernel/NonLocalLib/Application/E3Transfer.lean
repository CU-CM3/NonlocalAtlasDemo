module

public import NonLocalLib.Application.E12Energy
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# E3 · Passing a compact fractional Sobolev test through a distributional equation

For the fractional p-flux with an upper kernel bound, test first
against a smooth mollification of η. Scale the difference from η by
an arbitrary N > 0. Translation continuity in the Lp space of weighted
increments makes its energy at most one for all shifts in a sufficiently
small ball. After averaging, the tested identity bounds N times the
desired pairing independently of N. This proves that it vanishes.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3Transfer
open Real MeasureTheory Set Metric Filter Topology NonLocalLib.Kernel E12Energy TestSplit
open scoped ENNReal Convolution ContDiff Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {B Ω : Set E} {u φ η : E → ℝ} {K : E → E → ℝ}
    {p a Λ s ε : ℝ}

/-- Dividing by the fractional power of the distance puts one
increment in an ordinary Lp space. -/
def increment (p a : ℝ) (η : E → ℝ) (z : E × E) :=
  radial a (z.1-z.2) ^ p⁻¹ * (η z.1-η z.2)

omit [MeasurableSpace E] [BorelSpace E] in
theorem increment_pow (hp : 0 < p) (a : ℝ) (η : E → ℝ) (z : E × E) :
    ‖increment p a η z‖^p = density p a η z := by
  have h := rad_nn a (z.1-z.2)
  rw [increment,Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg h _),
    mul_rpow (rpow_nonneg h _) (abs_nonneg _),rpow_inv_rpow h hp.ne']
  rfl

theorem increment_mem [SecondCountableTopology E] (hp : 0 < p) (h : Space μ p a η) :
    MemLp (increment p a η) (ENNReal.ofReal p) (μ.prod μ) := by
  have hm := h.measurable
  have hi : Measurable (increment p a η) := by
    unfold increment radial
    fun_prop
  rw [← integrable_norm_rpow_iff hi.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  simpa only [increment_pow hp] using h.seminorm

def difference (η : E → ℝ) (h : E) (x : E) := η x - η (x-h)

omit [MeasurableSpace E] [BorelSpace E] in
theorem increment_diff (p a : ℝ) (η : E → ℝ) (h : E) :
    increment p a (difference η h) = increment p a η -
      (increment p a η ∘ (fun z => z-(h,h))) := by
  funext z
  simp only [increment,Pi.sub_apply,Function.comp_apply,Prod.fst_sub,Prod.snd_sub,
    sub_sub_sub_cancel_right,difference]
  ring

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

theorem small_increment (hp : 1 < p)
    (hm : MemLp (increment p a η) (ENNReal.ofReal p) (μ.prod μ)) :
    ∀ᶠ h in 𝓝 (0:E), Integrable (density p a (difference η h)) (μ.prod μ) ∧
      (∫ z, density p a (difference η h) z ∂μ.prod μ) ≤ 1 := by
  let F := increment p a η
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp' := zero_lt_one.trans hp
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp').ne'
  have ht : q ≠ ⊤ := ENNReal.ofReal_ne_top
  let τ (h : E) : C(E × E,E × E) := ⟨fun z => z-(h,h),by fun_prop⟩
  have hc : Continuous τ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : E × (E×E) => z.2-(z.1,z.1))
    fun_prop
  have hh (h : E) : MeasurePreserving (τ h) (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_sub_right μ h).prod (measurePreserving_sub_right μ h)
  have hf : Continuous (fun _ : E => hm.toLp F) := continuous_const
  have hd := (hf.sub (hf.compMeasurePreservingLp hc hh ht)).norm
  have he : ‖hm.toLp F - Lp.compMeasurePreserving (τ 0) (hh 0) (hm.toLp F)‖ < 1 := by
    have h0 : Lp.compMeasurePreserving (τ 0) (hh 0) (hm.toLp F) = hm.toLp F := by
      rw [Lp.toLp_compMeasurePreserving]
      apply MemLp.toLp_congr
      exact Eventually.of_forall fun z => by
        change F (z-0) = F z
        rw [sub_zero]
    rw [h0,sub_self,norm_zero]
    exact zero_lt_one
  filter_upwards [hd.continuousAt.eventually (gt_mem_nhds he)] with h hh'
  have hf' := hm.sub (hm.comp_measurePreserving (hh h))
  have hi := hf'.integrable_norm_rpow hq ht
  have ht' : ‖hf'.toLp _‖ < 1 := by
    rw [MemLp.toLp_sub hm (hm.comp_measurePreserving (hh h))]
    exact hh'
  rw [Lp.norm_toLp,hf'.eLpNorm_eq_integral_rpow_norm hq ht,
    ENNReal.toReal_ofReal hp'.le, ENNReal.toReal_ofReal (by positivity)] at ht'
  have hj := rpow_le_one (by positivity) ht'.le hp'.le
  rw [rpow_inv_rpow (by positivity) hp'.ne'] at hj
  rw [ENNReal.toReal_ofReal hp'.le] at hi
  have hd' : density p a (difference η h) =
      fun z => ‖(increment p a η - increment p a η ∘ τ h) z‖^p := by
    funext z
    rw [← increment_pow hp',increment_diff]
    rfl
  rw [hd']
  exact ⟨hi,hj⟩

theorem scaled_increment (hp : 1 < p) (hη : Space μ p a η) (N : ℝ) :
    ∀ᶠ h in 𝓝 (0:E), Integrable (density p a (difference (fun x => N*η x) h)) (μ.prod μ) ∧
      (∫ z, density p a (difference (fun x => N*η x) h) z ∂μ.prod μ) ≤ 1 := by
  apply small_increment hp
  have he : increment p a (fun x => N*η x) = fun z => N * increment p a η z := by
    funext z
    unfold increment
    ring
  rw [he]
  exact (increment_mem (zero_lt_one.trans hp) hη).const_mul _

abbrev form (K : E → E → ℝ) (p : ℝ) (u η : E → ℝ) :=
  test K (Caccioppoli.gradient p u) η

def budget (μ : Measure E) (Λ p a : ℝ) (u : E → ℝ) :=
  Λ * (1 + ∫ z, density p a u z ∂μ.prod μ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem small_test (hp : 1 < p) (hu : Space μ p a u) (hk : Upper μ a Λ K)
    (hm : Measurable η) (hd : Integrable (density p a η) (μ.prod μ))
    (h1 : (∫ z, density p a η z ∂μ.prod μ) ≤ 1) :
    Integrable (form K p u η) (μ.prod μ) ∧
      (∫ z, ‖form K p u η z‖ ∂μ.prod μ) ≤ budget μ Λ p a u := by
  have h2 := hu.measurable
  have h3 := hk.meas
  have hf : Measurable (form K p u η) := by
    unfold form test Caccioppoli.gradient PowerTest.flux PowerTest.clip
    fun_prop
  have he : ∀ᵐ z ∂μ.prod μ, ‖form K p u η z‖ ≤ Λ * (density p a η z + density p a u z) := by
    filter_upwards [hk.bound] with z hz
    simp only [Real.norm_eq_abs,form,test,Caccioppoli.gradient,abs_mul,flux_abs hp,
      abs_of_nonneg (hk.pos _ _),density]
    rw [mul_assoc]
    refine (mul_le_mul hz (pair_young hp (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
      (mul_nonneg hk.constant (rad_nn _ _))).trans ?_
    exact le_of_eq (by ring)
  have hi := ((hd.add hu.seminorm).const_mul Λ).mono' hf.aestronglyMeasurable he
  refine ⟨hi,(integral_mono_ae hi.norm ((hd.add hu.seminorm).const_mul Λ) he).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hd hu.seminorm,budget]
  exact mul_le_mul_of_nonneg_left (add_le_add_left h1 _) hk.constant

def averaged (ρ : E → ℝ) (K : E → E → ℝ) (p : ℝ) (u η : E → ℝ)
    (r : E × (E × E)) := ρ r.1 * form K p u (difference η r.1) r.2

variable {ρ : E → ℝ}

theorem average_bound (hp : 1 < p) (hu : Space μ p a u) (hk : Upper μ a Λ K)
    (hm : Measurable η) (hρ : Measurable ρ) (hi : Integrable ρ μ)
    (hn : ∀ x, 0 ≤ ρ x) (he : (∫ x, ρ x ∂μ) = 1)
    (hsmall : ∀ h, ρ h ≠ 0 → Integrable (density p a (difference η h)) (μ.prod μ) ∧
      (∫ z, density p a (difference η h) z ∂μ.prod μ) ≤ 1) :
    Integrable (averaged ρ K p u η) (μ.prod (μ.prod μ)) ∧
    ‖∫ z, averaged ρ K p u η z ∂μ.prod (μ.prod μ)‖ ≤ budget μ Λ p a u := by
  have h1 := hk.meas
  have h2 := hu.measurable
  have h3 : Measurable (fun z : E × (E × E) => K z.2.1 z.2.2) := h1.comp measurable_snd
  have hf : Measurable (averaged ρ K p u η) := by
    unfold averaged form test Caccioppoli.gradient PowerTest.flux PowerTest.clip difference
    fun_prop
  have hr (h : E) : Integrable (fun z => averaged ρ K p u η (h,z)) (μ.prod μ) ∧
      (∫ z, ‖averaged ρ K p u η (h,z)‖ ∂μ.prod μ) ≤ ρ h * budget μ Λ p a u := by
    by_cases h0 : ρ h = 0
    · simp [averaged,h0]
    obtain ⟨hd,hb⟩ := hsmall h h0
    obtain ⟨hj,hk⟩ := small_test hp hu hk (by
      unfold difference
      fun_prop) hd hb
    refine ⟨hj.const_mul (ρ h),?_⟩
    simp only [averaged,norm_mul,Real.norm_eq_abs (ρ h),abs_of_nonneg (hn h),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left hk (hn h)
  have hl : Integrable (fun h => ∫ z, ‖averaged ρ K p u η (h,z)‖ ∂μ.prod μ) μ := by
    refine (hi.mul_const (budget μ Λ p a u)).mono' (hf.norm.aestronglyMeasurable.integral_prod_right') ?_
    refine Eventually.of_forall fun h => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hr h).2
  have hf' := (integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (fun h => (hr h).1),hl⟩
  refine ⟨hf',(norm_integral_le_integral_norm _).trans ?_⟩
  rw [integral_prod _ hf'.norm]
  apply (integral_mono hl (hi.mul_const (budget μ Λ p a u)) (fun h => (hr h).2)).trans
  rw [integral_mul_const,he,one_mul]

abbrev mollify (μ : Measure E) (ρ η : E → ℝ) :=
  ρ ⋆[ContinuousLinearMap.mul ℝ ℝ,μ] η

theorem average_row (K : E → E → ℝ) (u : E → ℝ) (p : ℝ) (hi : Integrable η μ)
    (hc : HasCompactSupport ρ) (hr : Continuous ρ) (hρ : Integrable ρ μ)
    (he : (∫ x, ρ x ∂μ) = 1) (z : E × E) :
    (∫ h, averaged ρ K p u η (h,z) ∂μ) =
      form K p u η z - form K p u (mollify μ ρ η) z := by
  have hj (x : E) : Integrable (fun h => ρ h * η (x-h)) μ :=
    (hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hr hi.locallyIntegrable x).integrable
  let c := K z.1 z.2 * Caccioppoli.gradient p u z.1 z.2
  have ha : (fun h => averaged ρ K p u η (h,z)) = fun h =>
      c * (ρ h * (η z.1-η z.2) - (ρ h * η (z.1-h) - ρ h * η (z.2-h))) := by
    funext h
    simp only [averaged,form,test,difference,c]
    ring
  have hd : Integrable (fun h => ρ h * η (z.1-h) - ρ h * η (z.2-h)) μ :=
    (hj z.1).sub (hj z.2)
  rw [ha,integral_const_mul,integral_sub (hρ.mul_const _) hd,
    integral_mul_const,he,one_mul,integral_sub (hj z.1) (hj z.2)]
  rw [mul_sub]
  rfl

theorem smooth_support (hc : HasCompactSupport ρ) (hf : HasCompactSupport η)
    (hi : Integrable η μ) (hr : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ + tsupport η ⊆ Ω) :
    ContDiff ℝ ∞ (mollify μ ρ η) ∧ HasCompactSupport (mollify μ ρ η) ∧
      tsupport (mollify μ ρ η) ⊆ Ω := by
  have ht : Function.support (mollify μ ρ η) ⊆ tsupport ρ + tsupport η :=
    (support_convolution_subset _).trans
      (Set.add_subset_add (subset_tsupport ρ) (subset_tsupport η))
  have hk := IsCompact.add hc hf
  exact ⟨hc.contDiff_convolution_left _ hr hi.locallyIntegrable,
    HasCompactSupport.of_support_subset_isCompact hk ht,(closure_minimal ht hk.isClosed).trans hs⟩

/-- Distributional equation on the original smooth compact test class. -/
def SmoothWeak (μ : Measure E) (Ω : Set E) (K : E → E → ℝ) (p : ℝ) (u : E → ℝ) :=
  ∀ ζ : E → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω →
    (∫ z, form K p u ζ z ∂μ.prod μ) = 0

theorem scaled_bound (hp : 1 < p) (hu : Space μ p a u) (hη : Space μ p a η)
    (hi : Integrable η μ) (hk : Upper μ a Λ K)
    (hweak : SmoothWeak μ Ω K p u) (N : ℝ)
    (hc : HasCompactSupport ρ) (hr : ContDiff ℝ ∞ ρ) (hρ : Integrable ρ μ)
    (hn : ∀ x, 0 ≤ ρ x) (he : (∫ x, ρ x ∂μ) = 1)
    (hsm : ∀ h, ρ h ≠ 0 → Integrable (density p a (difference (fun x => N*η x) h)) (μ.prod μ) ∧
      (∫ z, density p a (difference (fun x => N*η x) h) z ∂μ.prod μ) ≤ 1)
    (hf : HasCompactSupport η) (hs : tsupport ρ + tsupport η ⊆ Ω) :
    ‖N * (∫ z, form K p u η z ∂μ.prod μ)‖ ≤ budget μ Λ p a u := by
  let f := fun x => N * η x
  have hf' : HasCompactSupport f := hf.comp_left (g := fun x => N*x) (mul_zero _)
  have hsf : tsupport f ⊆ tsupport η := tsupport_comp_subset (g := fun x => N*x) (mul_zero _) η
  have hif : Integrable f μ := hi.const_mul N
  obtain ⟨hζ,hζ',hζ''⟩ := smooth_support hc hf' hif hr
    ((Set.add_subset_add (Set.Subset.refl _) hsf).trans hs)
  have h0 := hweak _ hζ hζ' hζ''
  have hm : Measurable f := measurable_const.mul hη.measurable
  obtain ⟨ha,hb⟩ := average_bound hp hu hk hm hr.continuous.measurable hρ hn he hsm
  have hrow := average_row K u p hif hc hr.continuous hρ he
  have hform : form K p u f = fun z => N * form K p u η z := by
    funext z
    unfold form test f
    ring
  have hu' : Integrable (form K p u f) (μ.prod μ) := by
    rw [hform]
    exact (test_int hp hu hη hk hu.measurable (fun _ _ => rfl)).const_mul N
  have hζi : Integrable (form K p u (mollify μ ρ f)) (μ.prod μ) := by
    apply (hu'.sub ha.integral_prod_right).congr
    refine Eventually.of_forall fun z => ?_
    rw [Pi.sub_apply,hrow,sub_sub_cancel]
  rw [integral_prod_symm _ ha] at hb
  simp_rw [hrow] at hb
  rw [integral_sub hu' hζi,h0,sub_zero,hform,integral_const_mul] at hb
  exact hb

/-- Prove admissibility of a compact Sobolev test from the equation
for smooth tests. Neither a density theorem nor any equation for
nonsmooth tests is assumed. -/
theorem transfer (ho : IsOpen Ω) (hp : 1 < p) (hu : Space μ p a u)
    (hk : Upper μ a Λ K) (hweak : SmoothWeak μ Ω K p u)
    (hη : Space μ p a η) (hf : HasCompactSupport η) (ht : tsupport η ⊆ Ω) :
    (∫ z, form K p u η z ∂μ.prod μ) = 0 := by
  have hi : Integrable η μ := by
    have he := IntegrableOn.integrable_indicator (hη.local_l1 hp (IsCompact.measure_lt_top hf).ne)
      (isClosed_tsupport η).measurableSet
    rwa [indicator_eq_self.mpr (subset_tsupport η)] at he
  have hb (N : ℝ) : ‖N * (∫ z, form K p u η z ∂μ.prod μ)‖ ≤ budget μ Λ p a u := by
    obtain ⟨δ,hd,hδ⟩ := IsCompact.exists_thickening_subset_open hf ho ht
    obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp (scaled_increment hp hη N)
    let R := min r (δ/2)
    have hR : 0 < R := lt_min hr (by positivity)
    let β : ContDiffBump (0:E) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
    refine scaled_bound hp hu hη hi hk hweak N β.hasCompactSupport_normed
      β.contDiff_normed β.integrable_normed β.nonneg_normed β.integral_normed ?_ hf ?_
    · intro h h0
      have hm : h ∈ Function.support (β.normed μ) := h0
      rw [β.support_normed_eq] at hm
      exact hs (lt_of_lt_of_le (mem_ball.mp hm) (min_le_left r (δ/2)))
    · rw [β.tsupport_normed_eq]
      rintro _ ⟨x,hx,y,hy,rfl⟩
      apply hδ
      refine mem_thickening_iff.mpr ⟨y,hy,?_⟩
      rw [dist_add_self_left,← dist_zero_right]
      exact (mem_closedBall.mp hx).trans_lt
        ((min_le_right r (δ/2)).trans_lt (half_lt_self hd))
  by_contra hn
  let J := ∫ z, form K p u η z ∂μ.prod μ
  have hj : 0 < ‖J‖ := norm_pos_iff.mpr hn
  have hh := hb ((budget μ Λ p a u + 1) / ‖J‖)
  rw [norm_mul,Real.norm_eq_abs] at hh
  have he := (mul_le_mul_of_nonneg_right (le_abs_self _) hj.le).trans hh
  rw [div_mul_cancel₀ _ hj.ne'] at he
  linarith

end NonLocalLib.Application.E3Transfer
