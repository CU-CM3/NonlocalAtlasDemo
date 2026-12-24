module

public import NonLocalLib.Application.E1InteriorCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E1 · Cutoff error and tail bound at an intermediate level

Di Castro, Kuusi and Palatucci (2016), §4, estimates (4.5)–(4.6).
The radius r is the original scale, b the current radius, r/d the gap,
and H/d the gap from the old threshold k to the test threshold t.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1InteriorEnergy
open MeasureTheory Real Filter Set Metric NonLocalLib.Kernel E12Energy E1InteriorSupport
open Caccioppoli PowerTest E1InteriorCutoff
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {u φ : E → ℝ} {K : E → E → ℝ}
    {p a σ Λ M g r b t k d H δ : ℝ} {o : E}

def far (p a : ℝ) (u : E → ℝ) (o y : E) :=
  radial a (o-y) * clip (u y)^(p-1)

def exterior (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (r : ℝ) :=
  ∫ y in (ball o (r/2))ᶜ, far p (dim E+σ) u o y ∂μ

/-- The tail is evaluated at half the original radius. -/
def Tail (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (r : ℝ) :=
  ((r/2)^σ * exterior μ p σ u o r)^((p-1)⁻¹)

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem far_nn (p a : ℝ) (u : E → ℝ) (o y : E) : 0 ≤ far p a u o y :=
  mul_nonneg (rad_nn _ _) (rpow_nonneg (nonneg _) _)

theorem far_int (hp : 1 < p) (ha : 0 ≤ a) (hr : 0 < r) (hu : Space μ p a u)
    (hg : Integrable (gain p a) μ) (o : E) :
    Integrable (far p a u o) (μ.restrict (ball o (r/2))ᶜ) := by
  have hd : 0 < r/2 := by positivity
  have hs : Shift u u 0 := by
    have hh := (shift_both hu.measurable 0).1
    rwa [show above u 0 = u by funext x; simp [above]] at hh
  let A := fun x y : E => radial a (x-y)
  have hi := ((hg.comp_sub_left o).const_mul (shiftCost p 0 (r/2))).add
    (hu.finite.const_mul (dataCost p a (r/2)))
  have hm : Measurable (far p a u o) := by
    have := hu.measurable
    unfold far radial clip
    fun_prop
  refine hi.restrict.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  have hdist : r/2 ≤ ‖o-y‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact le_of_not_gt hy
  rw [Real.norm_eq_abs,abs_of_nonneg (far_nn _ _ _ _ _)]
  simpa only [one_mul,tail,A,far,Pi.add_apply] using
    tail_major (A := A) hp ha zero_le_one hs hd hdist
      (show A o y ≤ 1 * radial a (o-y) by rw [one_mul])

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem tail_nonneg (μ : Measure E) [μ.IsAddHaarMeasure] (p σ : ℝ) (u : E → ℝ)
    (o : E) (hr : 0 < r) : 0 ≤ Tail μ p σ u o r :=
  rpow_nonneg (mul_nonneg (by positivity) (integral_nonneg (far_nn _ _ _ _))) _

/-- The upper comparison holds almost everywhere. Each use of an exterior
row is restricted to a centre outside the exceptional set. -/
theorem row_bound (hp : 1 < p) (ha : 0 ≤ a) (hr : 0 < r)
    (hb : r / 2 ≤ b) (hb' : b ≤ r) (hd : 1 ≤ d) (ht : 0 ≤ t)
    (hu : Space μ p a u) (hg : Integrable (gain p a) μ)
    (hk : Upper μ a Λ K) (hc : Ramp o b (r/d) φ)
    (hf : RowsFinite μ (ball o b) p (above u t) φ K) :
    RowBound μ (ball o b) p (above u t) φ K
      (Λ * (2*d)^a * ∫ y in (ball o (r/2))ᶜ, far p a u o y ∂μ) := by
  have hd' := zero_lt_one.trans_le hd
  have hL := hk.constant
  have hi := far_int hp ha hr hu hg o
  have hsub : (ball o b)ᶜ ⊆ (ball o (r/2))ᶜ :=
    compl_subset_compl.mpr (ball_subset_ball hb)
  obtain ⟨_,hh⟩ := hf
  unfold RowBound
  filter_upwards [ae_restrict_of_ae hh,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hk.bound),
    ae_restrict_mem measurableSet_ball] with x hx hxy hx'
  intro hφ
  have h₁ := (hx (subset_tsupport φ hφ)).1
  have h₂ : Integrable (far p a u o) (μ.restrict (ball o b)ᶜ) :=
    hi.mono_measure (Measure.restrict_mono hsub le_rfl)
  unfold row
  apply (integral_mono_ae h₁ (h₂.const_mul (Λ*(2*d)^a)) ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
      (Eventually.of_forall (far_nn _ _ _ _)) (Eventually.of_forall hsub)) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_ball.compl,ae_restrict_of_ae hxy] with y hy hy'
  have hsep : r/d < ‖x-y‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact lt_of_not_ge fun h => hy (hc.innerGap x hφ (mem_closedBall.mpr h))
  have h₃ : 0 < ‖o-y‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact (show 0 < r/2 by positivity).trans_le (le_of_not_gt (hsub hy))
  have h₄ : ‖o-y‖ ≤ (2*d) * ‖x-y‖ := by
    have hb₁ := (mem_ball.mp hx').trans_le hb'
    rw [dist_eq_norm,norm_sub_rev] at hb₁
    have h₅ := (div_lt_iff₀' hd').mp hsep
    have h₆ := le_mul_of_one_le_left (norm_nonneg (x-y)) hd
    have h₇ := dist_triangle o x y
    simp only [dist_eq_norm] at h₇
    linarith only [h₇,hb₁,h₅,h₆]
  have h₇ : radial a (x-y) ≤ (2*d)^a * radial a (o-y) := by
    have h₈ := rpow_le_rpow_of_nonpos h₃ h₄ (neg_nonpos.mpr ha)
    rw [mul_rpow (by positivity) (norm_nonneg _)] at h₈
    apply le_trans _ (mul_le_mul_of_nonneg_left h₈ (rpow_nonneg (by positivity) a))
    unfold radial
    rw [← mul_assoc,← rpow_add (by positivity),add_neg_cancel,rpow_zero,one_mul]
  have h₉ : clip (above u t y)^(p-1) ≤ clip (u y)^(p-1) :=
    rpow_le_rpow (nonneg _) (max_le_max (sub_le_self _ ht) le_rfl) (sub_nonneg.mpr hp.le)
  have hk' : K x y ≤ Λ * ((2*d)^a * radial a (o-y)) :=
    hy'.trans (mul_le_mul_of_nonneg_left h₇ hL)
  exact (mul_le_mul hk' h₉ (rpow_nonneg (nonneg _) _) ((hk.pos x y).trans hk')).trans_eq
    (by unfold far; ring)

omit [μ.IsAddHaarMeasure] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem weighted (hp : 1 < p) (hu : Space μ p a u) (hk : 0 ≤ k)
    (ht : 0 < t-k) (hc : Ramp o b g φ)
    (hi : Integrable (multiplier p (above u t) φ) (μ.restrict (ball o b))) :
    (∫ x in ball o b, multiplier p (above u t) φ x ∂μ) ≤
      (t-k)^(-(p-1)) * moment μ (ball o b) p k u := by
  have hp' := zero_lt_one.trans hp
  unfold moment
  rw [← integral_const_mul]
  apply integral_mono hi ((trunc_int hp' hu hk).restrict.const_mul _)
  intro x
  dsimp only [multiplier,above,trunc]
  have h₁ := rpow_le_one (hc.pos x) (hc.top x) hp'.le
  apply (mul_le_of_le_one_right (nonneg _) h₁).trans
  by_cases hx : u x ≤ t
  · rw [clip,max_eq_right (sub_nonpos.mpr hx)]
    exact mul_nonneg (by positivity) (rpow_nonneg (nonneg _) _)
  have h₂ : t-k ≤ clip (u x-k) :=
    (sub_le_sub_right (le_of_not_ge hx) k).trans (le_max_left _ _)
  have h₃ : clip (u x-t) ≤ clip (u x-k) :=
    max_le_max (sub_le_sub_left (sub_pos.mp ht).le _) le_rfl
  rw [rpow_neg ht.le,← div_eq_inv_mul,le_div_iff₀ (rpow_pos_of_pos ht _),
    split_power hp (nonneg _),mul_comm]
  exact mul_le_mul (rpow_le_rpow ht.le h₂ (sub_nonneg.mpr hp.le)) h₃
    (nonneg _) (rpow_nonneg (nonneg _) _)

theorem remainder (hp : 0 < p) (hu : Space μ p a u) (hk : 0 ≤ k) (ht : k ≤ t)
    (hg : 0 < g) (hK : Upper μ a Λ K) (hc : Ramp o b g φ)
    (hf : Integrable (scaled p a g) μ)
    (hi : Integrable (error p (above u t) φ K)
      ((μ.restrict (ball o b)).prod (μ.restrict (ball o b)))) :
    (∫ z, error p (above u t) φ K z
      ∂(μ.restrict (ball o b)).prod (μ.restrict (ball o b))) ≤
      Λ * (2 * (∫ h, scaled p a g h ∂μ) * moment μ (ball o b) p k u) := by
  obtain ⟨h₁,h₂⟩ := scaled_pair hg (ball o b) hu hp hk hf
  apply (integral_mono_ae hi (h₁.const_mul Λ) ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h₂ hK.constant
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_of_ae hK.bound] with z hz
  let w := trunc p k u
  have hn (x : E) := trunc_pos p k u x
  have hm : max (clip (above u t z.1)) (clip (above u t z.2)) ^ p ≤ w z.1 + w z.2 := by
    rcases le_total (clip (above u t z.1)) (clip (above u t z.2)) with h|h
    · rw [max_eq_right h]
      exact (trunc_mono hp ht u z.2).trans (le_add_of_nonneg_left (hn _))
    rw [max_eq_left h]
    exact (trunc_mono hp ht u z.1).trans (le_add_of_nonneg_right (hn _))
  have hL := hK.constant
  have hd := rpow_le_rpow (abs_nonneg _) (hc.control z.1 z.2) hp.le
  apply (mul_le_mul (mul_le_mul hz hm (rpow_nonneg ((nonneg _).trans (le_max_left _ _)) _)
    (mul_nonneg hL (rad_nn _ _))) hd (rpow_nonneg (abs_nonneg _) _)
      (mul_nonneg (mul_nonneg hL (rad_nn _ _)) (add_nonneg (hn _) (hn _)))).trans_eq
  unfold scaled w
  ring

def prefactor (μ : Measure E) (p a σ Λ : ℝ) :=
  2^p * (constant p * Λ * 2 * (∫ h, gain p a h ∂μ) + 4 * Λ * 2^a * 2^σ)

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem prefactor_nn (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (a σ : ℝ)
    (hΛ : 0 ≤ Λ) : 0 ≤ prefactor μ p a σ Λ := by
  have h := zero_lt_one.trans hp
  have hG : 0 ≤ (∫ h, gain p a h ∂μ) := integral_nonneg (gain_pos _ _)
  unfold prefactor constant
  positivity

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem tail_rewrite (hp : 1 < p) (hr : 0 < r) (o : E) (u : E → ℝ)
    (μ : Measure E) [μ.IsAddHaarMeasure] (σ : ℝ) :
    exterior μ p σ u o r = 2^σ * r^(-σ) * Tail μ p σ u o r ^ (p-1) := by
  have hn : 0 ≤ exterior μ p σ u o r := integral_nonneg (far_nn _ _ _ _)
  rw [Tail,← rpow_mul (mul_nonneg (by positivity) hn),
    inv_mul_cancel₀ (sub_pos.mpr hp).ne',rpow_one,div_rpow hr.le (by norm_num),
    rpow_neg hr.le]
  have h₁ := rpow_pos_of_pos hr σ
  have h₂ := rpow_pos_of_pos (show (0:ℝ)<2 by norm_num) σ
  field_simp

theorem energy (hp : 1 < p) (_hσ : 0 < σ) (ha : 1 ≤ dim E + σ)
    (hr : 0 < r) (hb : r/2 ≤ b) (hb' : b ≤ r) (hd : 1 ≤ d)
    (hk : 0 ≤ k) (hH : 0 < H) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hT : δ * Tail μ p σ u o r ≤ H)
    (hu : Space μ p (dim E+σ) u) (hg : Integrable (gain p (dim E+σ)) μ)
    (hK : Upper μ (dim E+σ) Λ K) (hs : ∀ x y, K y x = K x y)
    (hw : Subsolution μ Ω p (dim E+σ) K u) (hΩ : ball o b ⊆ Ω)
    (hc : Ramp o b (r/d) φ) (ht : t = k + H/d) :
    let ν := μ.restrict (ball o b)
    let F := localized p (above u t) φ K
    Integrable F (ν.prod ν) ∧
      (∫ z, F z ∂ν.prod ν) ≤ prefactor μ p (dim E+σ) σ Λ *
        d^(dim E+σ+(p-1)) * δ^(-(p-1)) * r^(-σ) * moment μ (ball o b) p k u := by
  let a := dim E+σ
  let J := moment μ (ball o b) p k u
  let D := d^(a+(p-1)) * δ^(-(p-1)) * r^(-σ)
  let G := ∫ h, gain p a h ∂μ
  let L := Λ * (2*d)^a * exterior μ p σ u o r
  have hd' := zero_lt_one.trans_le hd
  have hL₀ := hK.constant
  have hL : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg (far_nn _ _ _ _))
  have hJ : 0 ≤ J := integral_nonneg (trunc_pos _ _ _)
  have hG : 0 ≤ G := integral_nonneg (gain_pos _ _)
  have hp' := zero_lt_one.trans hp
  have hδ₀ := hδ.1
  have ht' : t-k = H/d := by rw [ht]; ring
  have ht₀ : 0 < t-k := by rw [ht']; exact div_pos hH hd'
  have ht₁ := (sub_pos.mp ht₀).le
  have hR := div_pos hr hd'
  have h₀ := admissible isOpen_ball measure_ball_lt_top.ne hΩ hp
    (zero_le_one.trans ha) hg hu hw (shift_both hu.measurable t).1
    (by intro x y; simp only [above,sub_sub_sub_cancel_right]) hK hK
    hc.cut hc.compact hc.inside
  have h₁ := h₀.data L (row_bound hp (zero_le_one.trans ha) hr hb hb' hd
    (hk.trans ht₁) hu hg hK hc h₀.rows)
  have h₂ := localize hp ⟨h₁,fun _ _ => le_rfl,fun x y => (hs x y).le⟩
    (shift_above t h₀.equation)
  obtain ⟨hi,hi'⟩ := scale_gain hR hg
  have he := remainder hp' hu hk ht₁ hR hK hc hi h₁.remainder
  rw [hi'] at he
  have h₃ : (r/d)^(-σ) ≤ D := by
    rw [div_rpow hr.le hd'.le,rpow_neg hd'.le,div_inv_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (rpow_le_rpow_of_exponent_le hd
      (show σ ≤ a+(p-1) by unfold a; linarith [show 0 ≤ dim E from Nat.cast_nonneg _]))
    apply le_mul_of_one_le_right (by positivity)
    rw [rpow_neg hδ₀.le,← one_div,le_div_iff₀ (rpow_pos_of_pos hδ₀ _),one_mul]
    exact rpow_le_one hδ.1.le hδ.2 (sub_nonneg.mpr hp.le)
  have h₄ := he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₃ hG) (by norm_num : (0:ℝ) ≤ 2)) hJ) hL₀)
  have h₅ := weighted hp hu hk ht₀ hc h₁.weighted
  have h₆ : L * (t-k)^(-(p-1)) ≤ Λ * 2^a * 2^σ * D := by
    have h₇ : Tail μ p σ u o r ^ (p-1) ≤ (H / δ) ^ (p-1) :=
      rpow_le_rpow (tail_nonneg μ _ _ _ _ hr) ((le_div_iff₀' hδ₀).mpr hT)
        (sub_nonneg.mpr hp.le)
    unfold L
    rw [tail_rewrite hp hr,ht']
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₇
        (by positivity : 0 ≤ (2:ℝ)^σ * r^(-σ))) (by positivity :
          0 ≤ Λ * (2*d)^a)) (by positivity : 0 ≤ (H/d)^(-(p-1)))).trans_eq
    unfold D
    rw [mul_rpow (by norm_num) hd'.le,div_rpow hH.le hδ₀.le,
      div_rpow hH.le hd'.le,rpow_neg hH.le,rpow_neg hd'.le,rpow_neg hδ₀.le,
      rpow_add hd' a (p-1)]
    have h₈ := rpow_pos_of_pos hH (p-1)
    have h₉ := rpow_pos_of_pos hd' (p-1)
    have h₁₀ := rpow_pos_of_pos hδ₀ (p-1)
    field_simp
  have h₇ : L * (∫ x in ball o b, multiplier p (above u t) φ x ∂μ) ≤
      Λ * 2^a * 2^σ * D * J := (mul_le_mul_of_nonneg_left h₅ hL).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₆ hJ)
  have hC : 0 ≤ constant p := by unfold constant; positivity
  refine ⟨h₁.energy,h₂.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₄ hC) (show 4 * L *
      (∫ x in ball o b, multiplier p (above u t) φ x ∂μ) ≤
      4 * (Λ * 2^a * 2^σ * D * J) by linarith only [h₇]))
    (by positivity : 0 ≤ (2:ℝ)^p)).trans_eq
  unfold prefactor
  dsimp only [D,J,G,a]
  ring

#print axioms energy

end NonLocalLib.Application.E1InteriorEnergy
