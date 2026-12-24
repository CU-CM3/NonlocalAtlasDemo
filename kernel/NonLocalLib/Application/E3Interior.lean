module

public import NonLocalLib.Application.E2Interior
public import NonLocalLib.Application.E3Signed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E3 · Two signs for one frozen kernel

Kuusi, Mingione and Sire, arXiv:1406.7432v1 (2014), Theorem 2.2,
PDF p. 11, and §1.5, pp. 9–10.
SHA256 5295fe66204b229dbf5b6dacf5986e24f2e965adc09c007270069d1f6ee5c9d4.

The constant may depend on the fixed p. We keep coefficient one on
the tail. No parity of the original scalar law is presumed. At a zero
increment the adjusted multiplier is one, giving the same pairing.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3Interior
open MeasureTheory Real Set Metric Filter NonLocalLib.Kernel
open E12Energy E1InteriorSupport E1InteriorCutoff E1InteriorEnergy E1Interior
open E3Signed E3Transfer TestSplit Caccioppoli

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
    {u v : E → ℝ} {K : E → E → ℝ} {p a s L r : ℝ} {Φ : ℝ → ℝ} {o : E}

omit [μ.IsAddHaarMeasure] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] in
theorem reflected (hu : Space μ p a u) : Space μ p a (fun x => -u x) := by
  refine ⟨hu.measurable.neg,?_,?_⟩
  · simpa only [abs_neg] using hu.finite
  · have he : density p a (fun x => -u x) = density p a u := by
      funext z
      rw [density,density,neg_sub_neg,abs_sub_comm]
    rw [he]
    exact hu.seminorm

omit [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem absolute (hu : Space μ p a u) (hp : 0 < p) : Space μ p a (fun x => |u x|) := by
  have hm := hu.measurable
  refine ⟨hm.norm,?_,?_⟩
  · simpa only [abs_abs] using hu.finite
  refine hu.seminorm.mono' ?_ ?_
  · unfold density radial
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,density,density,abs_of_nonneg
      (mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _))]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) hp.le) (rad_nn _ _)

omit [μ.IsAddHaarMeasure] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] in
theorem two_sides (hw : Weak μ Ω p a K u) :
    Subsolution μ Ω p a K u ∧ Subsolution μ Ω p a K (fun x => -u x) := by
  refine ⟨fun η hη hf ht hn => (hw η hη hf ht hn).le,?_⟩
  intro η hη hf ht hn
  have he : test K (gradient p (fun x => -u x)) η =
      fun z => -test K (gradient p u) η z := by
    funext z
    simp only [test,gradient,PowerTest.flux,neg_sub_neg]
    ring
  rw [he,integral_neg,hw η hη hf ht hn,neg_zero]

omit [Nontrivial E] in
theorem frozen (ho : IsOpen Ω) (hp : 1 < p) (hu : Space μ p a u)
    (hl : EffectiveWeight.Law Φ p L) (hΦ : Continuous Φ)
    (hK : Measurable (fun z : E × E => K z.1 z.2))
    (he : SignedTest.Elliptic K (reference a) L)
    (hw : Distributional μ Ω K Φ u) :
    ∃ A, Upper μ a (L*L) A ∧
      (∀ᵐ z ∂μ.prod μ, (L*L)⁻¹ * radial a (z.1-z.2) ≤ A z.1 z.2) ∧
      Weak μ Ω p a A u := by
  have h := adjusted_upper (μ := μ) hu.measurable hl hΦ hK he
  have hc := EffectiveWeight.comparable hl he u
  have hd := zero_lt_one.trans_le hl.one
  refine ⟨EffectiveWeight.adjusted K Φ p u,h,?_,?_⟩
  · refine Eventually.of_forall fun z => ?_
    rw [← div_eq_inv_mul,div_le_iff₀' (mul_pos hd hd)]
    exact hc.lower _ _
  · intro η hη hf ht _
    exact transfer ho hp hu h (reduction hp hl hw) hη hf ht

omit [Nontrivial E] in
theorem major (hp : 1 < p) (hr : 0 < r) (ha : 0 ≤ dim E+s*p)
    (hg : Integrable (gain p (dim E+s*p)) μ)
    (hu : Space μ p (dim E+s*p) u) (hv : Space μ p (dim E+s*p) v)
    (hle : ∀ x, v x ≤ |u x|) (o : E) :
    Tail μ p (s*p) v o r ≤ Tail μ p (s*p) (fun x => |u x|) o r ∧
    mean μ v p o r ≤ mean μ (fun x => |u x|) p o r := by
  have hp' := zero_lt_one.trans hp
  have hu' := absolute hu hp'
  have h (x : E) : PowerTest.clip (v x) ≤ PowerTest.clip |u x| :=
    max_le_max (hle x) le_rfl
  constructor
  · apply rpow_le_rpow (mul_nonneg (by positivity) (integral_nonneg (far_nn _ _ _ _))) _
      (inv_nonneg.mpr (sub_nonneg.mpr hp.le))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono (far_int hp ha hr hv hg o) (far_int hp ha hr hu' hg o)
    intro y
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (PowerTest.nonneg _) (h y)
      (sub_nonneg.mpr hp.le)) (rad_nn _ _)
  · apply rpow_le_rpow (div_nonneg (integral_nonneg (trunc_pos _ _ _))
      (base_pos μ hr).le) _ (inv_nonneg.mpr hp'.le)
    apply div_le_div_of_nonneg_right _ (base_pos μ hr).le
    apply integral_mono (trunc_int hp' hv le_rfl).restrict
      (trunc_int hp' hu' le_rfl).restrict
    intro x
    simp only [trunc,sub_zero]
    exact rpow_le_rpow (PowerTest.nonneg _) (h x) hp'.le

-- claim: E3-t2-2@1
/-- Estimate (2.1) for a fixed exponent p, with an essential supremum.
The right hand side uses the whole absolute tail (1.14). Its coefficient
is one. No uniformity as p varies is asserted. The radial reference has
value zero on the diagonal where the test integrand vanishes. -/
theorem boundedness (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (Φ : ℝ → ℝ)
      (u : E → ℝ) (o : E) (r : ℝ), IsOpen Ω → 0 < r → ball o r ⊆ Ω →
      Space μ p (order E s p) u → EffectiveWeight.Law Φ p L → Continuous Φ →
      Measurable (fun z : E × E => K z.1 z.2) →
      SignedTest.Elliptic K (reference (order E s p)) L →
      Distributional μ Ω K Φ u →
      ∀ᵐ x ∂μ.restrict (ball o (r/2)),
        |u x| ≤ C * ((∫ y in ball o r, |u y|^p ∂μ) / μ.real (ball o r))^p⁻¹ +
          Tail μ p (s*p) (fun y => |u y|) o r := by
  have hL' := zero_lt_one.trans_le hL
  have hL₂ := mul_pos hL' hL'
  obtain ⟨C,hC,h⟩ := E2Interior.directional μ hp hs (inv_pos.mpr hL₂) hL₂.le
  refine ⟨C,hC,?_⟩
  intro Ω K Φ u o r ho hr hΩ hu hl hΦ hK he hw
  have hp' := zero_lt_one.trans hp
  have ha : dim E < dim E+s*p := lt_add_of_pos_right _ (mul_pos hs.1 hp')
  have hb : dim E+s*p < dim E+p := add_lt_add_right (mul_lt_of_lt_one_left hp' hs.2) _
  have hg := gain_int μ ha hb
  obtain ⟨A,hU,hD,hW⟩ := frozen ho hp hu hl hΦ hK he hw
  obtain ⟨hp₁,hp₂⟩ := two_sides hW
  have side (v : E → ℝ) (hv : Space μ p (order E s p) v)
      (hS : Subsolution μ Ω p (order E s p) A v) (habs : ∀ x, v x ≤ |u x|) :
      ∀ᵐ x ∂μ.restrict (ball o (r/2)),
        v x ≤ C * mean μ (fun y => |u y|) p o r + Tail μ p (s*p) (fun y => |u y|) o r := by
    have hi := h Ω A v o r 1 hr hΩ ⟨zero_lt_one,le_rfl⟩ hv hS hU hD
    obtain ⟨hT,hM⟩ := major hp hr ((dim_pos (E := E)).le.trans ha.le) hg hu hv habs o
    filter_upwards [hi] with x hx
    rw [one_mul,one_rpow,mul_one,add_comm] at hx
    exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left hM hC.le) hT)
  have hm : mean μ (fun x => |u x|) p o r =
      ((∫ y in ball o r, |u y|^p ∂μ) / μ.real (ball o r))^p⁻¹ := by
    rw [mean_eq μ _ _ _ hr]
    simp only [max_eq_left (abs_nonneg (u _))]
  rw [← hm]
  filter_upwards [side u hu hp₁ (fun x => le_abs_self _),
    side (fun x => -u x) (reflected hu) hp₂ (fun x => neg_le_abs _)] with x hx hy
  exact abs_le.mpr ⟨neg_le.mp hy,hx⟩

#print axioms boundedness

end NonLocalLib.Application.E3Interior
