module

public import NonLocalLib.Application.E3Transfer
public import NonLocalLib.Application.E3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Signed Caccioppoli estimate from distributional testing

Kuusi, Mingione and Sire (2014), equations (1.3) and (1.4), Definition 1
on p. 5, and Theorem 2.1 on p. 11. Both signs of the smooth cutoff are
allowed. We assign zero to the kernel on the diagonal. This value never
affects the equation since Φ(0)=0.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3Signed
open Real MeasureTheory Set Metric Filter Topology NonLocalLib.Kernel E12Energy E3Transfer
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {B Ω : Set E} {u φ η : E → ℝ} {K : E → E → ℝ}
    {p a L M s : ℝ} {Φ : ℝ → ℝ}

def reference (a : ℝ) (x y : E) := radial a (x-y)

structure Limit (B : Set E) (φ : E → ℝ) (M : ℝ) : Prop where
  constant : 0 ≤ M
  meas : Measurable φ
  bound : ∀ x, |φ x| ≤ M
  off : ∀ x ∉ B, φ x = 0
  osc : ∀ x y, |φ x-φ y| ≤ M * min ‖x-y‖ 1

omit [BorelSpace E] in
theorem Limit.power (h : Limit B φ M) (hp : 1 < p) :
    Limit B (fun x => |φ x|^p) (p * M^(p-1) * M) := by
  have hd : Cut B (fun x => |φ x|) M := by
    refine ⟨h.constant,h.meas.norm,fun _ => abs_nonneg _,h.bound,?_,?_⟩
    · intro x hx
      rw [h.off _ hx,abs_zero]
    · exact fun x y => (abs_abs_sub_abs_le_abs_sub _ _).trans (h.osc x y)
  have hc := hd.power hp
  exact ⟨hc.constant,hc.meas,fun x => (abs_of_nonneg (hc.pos x)).trans_le (hc.bound x),
    hc.support,hc.osc⟩

theorem cutoff [NormedSpace ℝ E] (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ B) :
    ∃ M, Limit B φ M := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ one_ne_zero
  have hb (x : E) : |φ x| ≤ C := (Real.norm_eq_abs _).symm.trans_le (hC x)
  have hn := (abs_nonneg _).trans (hb 0)
  refine ⟨max (2*C) (L:ℝ),L.coe_nonneg.trans (le_max_right _ _),hφ.continuous.measurable,
    fun x => (hb x).trans ((show C ≤ 2*C by linarith).trans (le_max_left _ _)),?_,?_⟩
  · intro x hx
    by_contra hx'
    exact hx (ht (subset_tsupport φ hx'))
  · intro x y
    rcases le_total ‖x-y‖ 1 with h|h
    · rw [min_eq_left h]
      have hd := hL.dist_le_mul x y
      rw [Real.dist_eq,dist_eq_norm] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · rw [min_eq_right h,mul_one]
      apply (abs_sub _ _).trans
      exact (show |φ x|+|φ y| ≤ 2*C by linarith [hb x,hb y]).trans (le_max_left _ _)

def remainder (p a : ℝ) (u φ : E → ℝ) (z : E × E) :=
  radial a (z.1-z.2) * (|u z.1|^p + |u z.2|^p) * |φ z.1-φ z.2|^p

omit [MeasurableSpace E] [BorelSpace E] in
theorem remainder_nn (p a : ℝ) (u φ : E → ℝ) (z : E × E) : 0 ≤ remainder p a u φ z := by
  unfold remainder radial
  positivity

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

theorem remainder_int (hp : 0 ≤ p) (hu : Space μ p a u)
    (hc : Limit B φ M) (hg : Integrable (gain p a) μ) :
    Integrable (remainder p a u φ) (μ.prod μ) := by
  have hm := pair_int (hu.measurable.norm.pow_const p) hu.finite hg
  refine (hm.const_mul (M^p)).mono' ?_ ?_
  · have h1 := hu.measurable
    have h2 := hc.meas
    unfold remainder radial
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (remainder_nn _ _ _ _ _)]
    have hn : 0 ≤ min ‖z.1-z.2‖ 1 := le_min (norm_nonneg _) zero_le_one
    have hd := rpow_le_rpow (abs_nonneg _) (hc.osc z.1 z.2) hp
    rw [mul_rpow hc.constant hn] at hd
    unfold remainder gain
    apply (mul_le_mul_of_nonneg_left hd
      (mul_nonneg (rad_nn _ _) (by positivity : 0 ≤ |u z.1|^p + |u z.2|^p))).trans
    simp only [Real.norm_eq_abs]
    exact le_of_eq (by ring)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem product_bound (hp : 0 ≤ p) (hc : Limit B φ M) (a : ℝ) (u : E → ℝ)
    (z : E × E) : density p a (fun x => u x * φ x) z ≤
      2^p * (M^p * density p a u z + remainder p a u φ z) := by
  rcases z with ⟨x,y⟩
  have hm := hc.constant
  have h0 : |u x*φ x - u y*φ y| ≤ M*|u x-u y| + |u y| * |φ x-φ y| := by
    apply (abs_sub_le _ (u y*φ x) _).trans
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,mul_comm (|u x-u y|)]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hc.bound x) (abs_nonneg _)) _
  have h1 := (rpow_le_rpow (abs_nonneg _) h0 hp).trans
    (PowerTest.sum_power hp (mul_nonneg hm (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [mul_rpow hm (abs_nonneg _),mul_rpow (abs_nonneg _) (abs_nonneg _)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (rad_nn a (x-y))
  have h3 := mul_nonneg (mul_nonneg (rad_nn a (x-y)) (rpow_nonneg (abs_nonneg (u x)) p))
    (rpow_nonneg (abs_nonneg (φ x-φ y)) p)
  simp only [density,remainder]
  linarith only [h2, mul_nonneg (show 0 ≤ (2:ℝ)^p by positivity) h3]

theorem multiply (hp : 0 ≤ p) (hu : Space μ p a u) (hc : Limit B φ M)
    (hg : Integrable (gain p a) μ) : Space μ p a (fun x => u x * φ x) := by
  have hm := hu.measurable.mul hc.meas
  refine ⟨hm,?_,?_⟩
  · refine (hu.finite.mul_const (M^p)).mono' (hm.norm.pow_const _).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),abs_mul,
      mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) (hc.bound x) hp)
      (rpow_nonneg (abs_nonneg _) _)
  · have hr := remainder_int hp hu hc hg
    refine (((hu.seminorm.const_mul (M^p)).add hr).const_mul ((2:ℝ)^p)).mono' ?_ ?_
    · have h1 := hu.measurable
      have h2 := hc.meas
      unfold density radial
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ density p a (fun x => u x * φ x) z from
        mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _))]
      exact product_bound hp hc a u z

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem finite_cutoff [SecondCountableTopology E] (hu : Measurable u) (hφ : Measurable φ)
    (hr : Integrable (remainder p a u φ) (μ.prod μ)) :
    Integrable (SignedTest.residual p u φ (reference a)) (μ.prod μ) := by
  refine hr.mono' ?_ ?_
  · unfold SignedTest.residual reference radial
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun z => ?_
    have hn : max |u z.1| |u z.2| ^ p ≤ |u z.1|^p + |u z.2|^p := by
      rcases le_total (|u z.1|) (|u z.2|) with h|h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    rw [Real.norm_eq_abs,SignedTest.residual,reference,abs_of_nonneg
      (mul_nonneg (mul_nonneg (rad_nn _ _) (by positivity)) (by positivity))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (rad_nn _ _)) (by positivity)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem finite_crossing [SFinite μ] [SecondCountableTopology E] (hp : 1 < p)
    (hu : Measurable u) (hc : Limit B φ M) (hB : MeasurableSet B)
    (hr : Integrable (remainder p a u φ) (μ.prod μ)) :
    Integrable (fun z : E × E => SignedTest.row p u (reference a) z.1 z.2 *
      SignedTest.weighted p u φ z.1) ((μ.restrict B).prod (μ.restrict Bᶜ)) := by
  rw [Measure.prod_restrict]
  refine hr.restrict.mono' ?_ ?_
  · have hφ := hc.meas
    unfold SignedTest.row SignedTest.weighted reference radial
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem (hB.prod hB.compl)] with z hz
    rw [Real.norm_eq_abs,SignedTest.row,SignedTest.weighted,reference,remainder,hc.off z.2 hz.2,
      sub_zero,abs_of_nonneg (mul_nonneg (mul_nonneg (rad_nn _ _) (by positivity)) (by positivity))]
    rw [mul_assoc,← mul_assoc _ (|u z.1|),mul_assoc (radial _ _) (_ + _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pair_young hp (abs_nonneg _) (abs_nonneg _)) (by positivity)) (rad_nn _ _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem adjusted_upper (hu : Measurable u) (ha : EffectiveWeight.Law Φ p L)
    (hΦ : Continuous Φ) (hK : Measurable (fun z : E × E => K z.1 z.2))
    (he : SignedTest.Elliptic K (reference a) L) :
    Upper μ a (L*L) (EffectiveWeight.adjusted K Φ p u) := by
  have hd := EffectiveWeight.comparable ha he u
  refine ⟨hd.pos,?_,hd.kernel,Eventually.of_forall (fun z => hd.upper z.1 z.2)⟩
  have hm : Measurable (EffectiveWeight.factor Φ p) := by
    unfold EffectiveWeight.factor
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      ((hΦ.measurable.mul measurable_id).div (measurable_id.norm.pow_const _))
  exact (hm.comp ((hu.comp measurable_fst).sub (hu.comp measurable_snd))).mul hK

def tails (μ : Measure E) (B : Set E) (p a : ℝ) (u : E → ℝ) (x : E) :=
  ∫ y in Bᶜ, SignedTest.row p u (reference a) x y ∂μ

theorem clip_abs (x : ℝ) : PowerTest.clip |x| = |x| := max_eq_left (abs_nonneg x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem abs_shift (hu : Measurable u) : Shift u (fun x => |u x|) 0 := by
  refine ⟨hu.norm,?_,?_⟩
  · intro x
    simp only [clip_abs,abs_zero,add_zero,le_refl]
  · intro x y
    simp only [clip_abs]
    exact abs_abs_sub_abs_le_abs_sub _ _

theorem tails_bounded (ho : IsOpen B) (hp : 1 < p) (ha : 0 ≤ a) (hu : Space μ p a u)
    (hg : Integrable (gain p a) μ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ B) :
    (∀ x ∈ tsupport φ, Integrable (SignedTest.row p u (reference a) x) (μ.restrict Bᶜ)) ∧
      BddAbove (tails μ B p a u '' tsupport φ) := by
  obtain ⟨δ,hd,hδ⟩ := IsCompact.exists_thickening_subset_open hc ho ht
  let b := shiftCost p 0 δ * (∫ z, gain p a z ∂μ) + dataCost p a δ * (∫ y, |u y|^p ∂μ)
  have bound (x : E) (h : x ∈ tsupport φ) :
      Integrable (SignedTest.row p u (reference a) x) (μ.restrict Bᶜ) ∧ tails μ B p a u x ≤ b := by
    let f := fun y => shiftCost p 0 δ * gain p a (x-y) + dataCost p a δ * |u y|^p
    have hf : Integrable f μ := ((hg.comp_sub_left x).const_mul (shiftCost p 0 δ)).add
      (hu.finite.const_mul (dataCost p a δ))
    have hle : SignedTest.row p u (reference a) x ≤ᵐ[μ.restrict Bᶜ] f := by
      filter_upwards [ae_restrict_mem ho.measurableSet.compl] with y hy
      have hxy : δ ≤ ‖x-y‖ := by
        by_contra! hlt
        apply hy
        apply hδ
        exact mem_thickening_iff.mpr ⟨x,h,by rwa [dist_comm,dist_eq_norm]⟩
      have h₁ : reference a x y ≤ 1 * radial a (x-y) := by rw [reference,one_mul]
      have h₂ := tail_major hp ha zero_le_one (abs_shift hu.measurable) hd hxy h₁
      simpa only [Caccioppoli.tail,clip_abs,one_mul,SignedTest.row,f] using h₂
    have hi : Integrable (SignedTest.row p u (reference a) x) (μ.restrict Bᶜ) := by
      apply hf.restrict.mono'
      · have hm := hu.measurable
        unfold SignedTest.row reference radial
        exact Measurable.aestronglyMeasurable (by fun_prop)
      · filter_upwards [hle] with y hy
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ SignedTest.row p u (reference a) x y from
          mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _))]
        exact hy
    refine ⟨hi,(integral_mono_ae hi hf.restrict hle).trans ?_⟩
    have hn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun y =>
      add_nonneg (mul_nonneg (cost_nn p a 0 hd).1 (gain_pos _ _ _))
        (mul_nonneg (cost_nn p a 0 hd).2 (rpow_nonneg (abs_nonneg _) _))
    apply (setIntegral_le_integral hf hn).trans
    dsimp only [f,b]
    rw [integral_add ((hg.comp_sub_left x).const_mul _)
      (hu.finite.const_mul _),integral_const_mul,integral_const_mul,integral_sub_left_eq_self]
  refine ⟨fun x hx => (bound x hx).1,b,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (bound x hx).2

/-- The equation in Definition 1 with zero right hand side and
only smooth compactly supported test functions. -/
def Distributional (μ : Measure E) (Ω : Set E) (K : E → E → ℝ)
    (Φ : ℝ → ℝ) (u : E → ℝ) : Prop :=
  ∀ ζ : E → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω →
    (∫ z : E × E, K z.1 z.2 * Φ (u z.1-u z.2) * (ζ z.1-ζ z.2) ∂μ.prod μ) = 0

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem reduction (hp : 1 < p) (ha : EffectiveWeight.Law Φ p L)
    (hw : Distributional μ Ω K Φ u) :
    SmoothWeak μ Ω (EffectiveWeight.adjusted K Φ p u) p u := by
  intro ζ hd hf ht
  have h := hw ζ hd hf ht
  rw [← EffectiveWeight.identity hp ha ζ (k := K) (u := u)] at h
  exact h

/-- Interior inequality with the ordinary supremum of the
unnormalized exterior tails on the cutoff support. -/
def Estimate (μ : Measure E) (B : Set E) (p a L : ℝ) (u φ : E → ℝ) :=
  (∫ z, SignedTest.energy p u φ (reference a) z ∂(μ.restrict B).prod (μ.restrict B)) ≤
    2^p * (L*L) * ((L*L) *
      (SignedTest.cost p * (∫ z, SignedTest.residual p u φ (reference a) z
        ∂(μ.restrict B).prod (μ.restrict B)) +
      4 * sSup (tails μ B p a u '' tsupport φ) * ∫ x in B, SignedTest.weighted p u φ x ∂μ))

theorem from_tests (ho : IsOpen Ω) (hB : IsOpen B) (hB' : μ B ≠ ⊤) (hi : B ⊆ Ω)
    (hp : 1 < p) (ha : 0 ≤ a) (hg : Integrable (gain p a) μ) (hu : Space μ p a u)
    (hl : EffectiveWeight.Law Φ p L) (hΦ : Continuous Φ)
    (hK : Measurable (fun z : E × E => K z.1 z.2))
    (he : SignedTest.Elliptic K (reference a) L)
    (hw : Distributional μ Ω K Φ u) (hc : Limit B φ M)
    (hf : HasCompactSupport φ) (ht : tsupport φ ⊆ B) :
    Estimate μ B p a L u φ := by
  have hp' := zero_lt_one.trans hp
  have hm := hB.measurableSet
  have hr := remainder_int hp'.le hu hc hg
  have hφ := multiply hp'.le hu hc hg
  have hη : Space μ p a (SignedTest.v p u φ) := multiply hp'.le hu (hc.power hp) hg
  have hz : tsupport (SignedTest.v p u φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    apply subset_tsupport
    intro he
    apply hx
    change φ x = 0 at he
    rw [SignedTest.v,he,abs_zero,zero_rpow hp'.ne',mul_zero]
  have hη' : HasCompactSupport (SignedTest.v p u φ) :=
    IsCompact.of_isClosed_subset hf (isClosed_tsupport _) hz
  have hk := adjusted_upper (μ := μ) hu.measurable hl hΦ hK he
  have hi' := transfer ho hp hu hk (reduction hp hl hw) hη hη' (hz.trans (ht.trans hi))
  have hs := (tails_bounded hB hp ha hu hg hf ht).2
  apply E3.signedEnergy (μ := μ.restrict B) (ν := μ.restrict Bᶜ) hp hl he
  · refine ⟨?_,?_,?_,?_,?_,finite_crossing hp hu.measurable hc hm hr,?_⟩
    · filter_upwards [ae_restrict_mem hm.compl] with x hx
      exact hc.off x hx
    · rw [Measure.restrict_add_restrict_compl hm]
      exact test_int hp hu hη hk hu.measurable (fun _ _ => rfl)
    · rw [Measure.prod_restrict]
      exact hφ.seminorm.restrict
    · rw [Measure.prod_restrict]
      exact (finite_cutoff hu.measurable hc.meas hr).restrict
    · apply (hη.local_l1 hp hB').abs.congr
      refine Eventually.of_forall fun x => ?_
      change |u x * |φ x|^p| = |u x| * |φ x|^p
      rw [abs_mul,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    · exact Eventually.of_forall fun x hx => le_csSup hs ⟨x,subset_tsupport φ hx,rfl⟩
  · rw [Measure.restrict_add_restrict_compl hm]
    rw [← EffectiveWeight.identity hp hl _ (k := K) (u := u)]
    exact hi'

-- claim: E3-t2-1@1
/-- Theorem 2.1 for a general scalar law and measurable kernel.
Start from the distributional equation and prove the signed estimate
without assuming availability of the nonsmooth Sobolev test. -/
theorem signed [Nontrivial E] (ho : IsOpen Ω) (hB : IsOpen B) (hB' : μ B ≠ ⊤)
    (hi : B ⊆ Ω) (hp : 1 < p) (hs : s ∈ Ioo (0:ℝ) 1)
    (hu : Space μ p (order E s p) u) (hl : EffectiveWeight.Law Φ p L) (hΦ : Continuous Φ)
    (hK : Measurable (fun z : E × E => K z.1 z.2))
    (he : SignedTest.Elliptic K (reference (order E s p)) L)
    (hw : Distributional μ Ω K Φ u)
    (hd : ContDiff ℝ 1 φ) (hf : HasCompactSupport φ) (ht : tsupport φ ⊆ B) :
    Estimate μ B p (order E s p) L u φ := by
  have hp' := zero_lt_one.trans hp
  have ha : (Module.finrank ℝ E : ℝ) < order E s p := lt_add_of_pos_right _ (mul_pos hs.1 hp')
  have ha' : order E s p < (Module.finrank ℝ E : ℝ) + p :=
    add_lt_add_right (mul_lt_of_lt_one_left hp' hs.2) _
  obtain ⟨M,hc⟩ := cutoff hd hf ht
  exact from_tests ho hB hB' hi hp ((Nat.cast_nonneg _).trans ha.le) (gain_int μ ha ha')
    hu hl hΦ hK he hw hc hf ht

#print axioms signed

end NonLocalLib.Application.E3Signed
