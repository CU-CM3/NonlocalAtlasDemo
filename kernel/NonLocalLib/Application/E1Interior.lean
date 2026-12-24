module

public import NonLocalLib.Application.E1InteriorStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E1 · Interior essential upper bound

Di Castro, Kuusi and Palatucci, published version, 2016.
Theorem 1.1, PDF p. 3, equation (1.6) and §4.
https://www.numdam.org/item/AIHPC_2016__33_5_1279_0.pdf
SHA256 465a018a97cdbc82d19867fef7d7066997676607fc7c044ae009bf435aea175d.

The supremum is essential. The cutoff gap controls the case where
the radius capturing the support mass goes outside the current ball.
This gives the exponent in the original statement even if sp ≥ n.
All radii, levels, contraction factors and constants are independent
of the representative of the Sobolev function. The reference measure
is fixed, as is its unit-ball volume.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1Interior
open MeasureTheory Real Filter Set Metric Topology NonLocalLib.Kernel E12Energy E1InteriorSupport
open Caccioppoli PowerTest E1InteriorCutoff E1InteriorEnergy E1InteriorStep
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {u : E → ℝ} {K : E → E → ℝ}
    {p σ Λ l r b H δ s a : ℝ} {o : E}

/-- Choice of barrier independent of the level, tail, radius and δ. -/
theorem barrier {A b γ p : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hγ : 0 < γ) (hp : 1 < p) :
    ∃ C > (0:ℝ), ∃ q ∈ Ioo (0:ℝ) 1, b * q^γ ≤ 1 ∧
      ∀ δ > (0:ℝ), A * δ^(-(p-1)) *
        (((δ^((p-1)/(p*γ))/C)^p)^γ) ≤ q := by
  have hp' := zero_lt_one.trans hp
  let q := (1 / (b+1))^γ⁻¹
  have hj : 0 < 1/(b+1) := by positivity
  have hq : 0 < q := rpow_pos_of_pos hj _
  have hq' : q < 1 := rpow_lt_one hj.le
    ((div_lt_one (by positivity)).mpr (by linarith)) (inv_pos.mpr hγ)
  let C := (A/q)^((p*γ)⁻¹)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,q,⟨hq,hq'⟩,?_,?_⟩
  · unfold q
    rw [← rpow_mul hj.le,inv_mul_cancel₀ hγ.ne',rpow_one,← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  intro δ hδ
  have h₁ : C^(p*γ) = A/q := by
    unfold C
    rw [← rpow_mul (by positivity),inv_mul_cancel₀ (mul_pos hp' hγ).ne',rpow_one]
  apply le_of_eq
  rw [← rpow_mul (by positivity),div_rpow (by positivity) hC.le,h₁,
    ← rpow_mul hδ.le,div_mul_cancel₀ _ (mul_pos hp' hγ).ne',rpow_neg hδ.le]
  have := rpow_pos_of_pos hδ (p-1)
  field_simp

def scale (j : ℕ) := 8 * (2:ℝ)^j
def radius (r : ℝ) (j : ℕ) := r/2 + 4 * (r/scale j)
def level (H : ℝ) (j : ℕ) := H - 8 * (H/scale j)

theorem eight (j : ℕ) : 8 ≤ scale j := by
  have h := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)
  unfold scale
  linarith

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem radii (hr : 0 < r) (j : ℕ) :
    r/2 ≤ radius r j ∧ radius r j ≤ r ∧
      radius r (j+1) = radius r j - 2*(r/scale j) := by
  have hd := scale_pos j
  have hh := div_le_div_of_nonneg_left hr.le (by norm_num : (0:ℝ)<8) (eight j)
  unfold radius
  refine ⟨le_add_of_nonneg_right (by positivity),by linarith only [hh],?_⟩
  rw [show scale (j+1) = scale j * 2 by unfold scale; ring]
  field_simp
  ring

theorem levels (hH : 0 < H) (j : ℕ) :
    0 ≤ level H j ∧ level H j ≤ H ∧ level H j + H / scale j ≤ level H (j+1) := by
  have hd := scale_pos j
  have hh := div_le_div_of_nonneg_left hH.le (by norm_num : (0:ℝ)<8) (eight j)
  have he : H / scale (j+1) = (H/scale j) / 2 := by
    rw [show scale (j+1) = scale j * 2 by unfold scale; ring]
    field_simp
  unfold level
  rw [he]
  have ht := div_pos hH hd
  constructor
  · linarith only [hh]
  constructor <;> linarith only [ht]

theorem scale_power (a : ℝ) (j : ℕ) : scale j ^ a = 8^a * ((2:ℝ)^a)^j := by
  unfold scale
  rw [mul_rpow (by norm_num) (by positivity),← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (j:ℝ) a,rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

def base (μ : Measure E) (r : ℝ) := E6Coercivity.unitVol μ * r^(dim E)

/-- Lp mean of the positive part. -/
def mean (μ : Measure E) (u : E → ℝ) (p : ℝ) (o : E) (r : ℝ) :=
  (moment μ (ball o r) p 0 u / base μ r)^p⁻¹

theorem base_eq (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (hr : 0 < r) :
    base μ r = μ.real (ball o r) := by
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball μ o r,
    Measure.addHaar_real_closedBall μ o hr.le,base,dim,rpow_natCast,mul_comm]
  rfl

omit [BorelSpace E] [Nontrivial E] in
theorem base_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    0 < base μ r := mul_pos (E6Coercivity.unit_pos μ) (rpow_pos_of_pos hr _)

omit [BorelSpace E] [Nontrivial E] in
theorem mean_nn (μ : Measure E) [μ.IsAddHaarMeasure] (u : E → ℝ) (p : ℝ) (o : E)
    (hr : 0 < r) : 0 ≤ mean μ u p o r :=
  rpow_nonneg (div_nonneg (integral_nonneg (trunc_pos _ _ _)) (base_pos μ hr).le) _

omit [BorelSpace E] [Nontrivial E] in
theorem mean_pow (μ : Measure E) [μ.IsAddHaarMeasure] (u : E → ℝ) (hp : 0 < p)
    (o : E) (hr : 0 < r) :
    mean μ u p o r ^ p = moment μ (ball o r) p 0 u / base μ r := by
  have hm : 0 ≤ moment μ (ball o r) p 0 u := integral_nonneg (trunc_pos _ _ _)
  rw [mean,← rpow_mul (div_nonneg hm (base_pos μ hr).le),inv_mul_cancel₀ hp.ne',rpow_one]

omit [BorelSpace E] [Nontrivial E] in
theorem initial (hp : 0 < p) (hr : 0 < r) (hH : 0 < H)
    {C : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (h : C * δ^(-a) * mean μ u p o r ≤ H) :
    Iter μ u o p r H (radius r 0) (level H 0) ≤ (δ^a / C)^p := by
  have hδa := rpow_pos_of_pos hδ a
  have h₁ : mean μ u p o r / H ≤ δ^a / C := by
    rw [div_le_div_iff₀ hH hC]
    rw [rpow_neg hδ.le] at h
    have hh := mul_le_mul_of_nonneg_left h hδa.le
    rw [show δ^a * (C * (δ^a)⁻¹ * mean μ u p o r) = mean μ u p o r * C by
      field_simp] at hh
    exact hh
  have h₂ := rpow_le_rpow (div_nonneg (mean_nn μ u p o hr) hH.le) h₁ hp.le
  rw [div_rpow (mean_nn μ u p o hr) hH.le,mean_pow μ u hp o hr,div_div] at h₂
  rw [Iter,show radius r 0 = r by simp [radius,scale]; ring,
    show level H 0 = 0 by simp [level,scale]; ring]
  exact h₂

omit [μ.IsAddHaarMeasure] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [BorelSpace E] in
theorem vanish (hp : 0 < p) (hu : Space μ p a u) {B : Set E}
    (hH : 0 ≤ H) (hz : moment μ B p H u ≤ 0) :
    ∀ᵐ x ∂μ.restrict B, u x ≤ H := by
  have hi : Integrable (trunc p H u) (μ.restrict B) := (trunc_int hp hu hH).restrict
  have hn : 0 ≤ᵐ[μ.restrict B] trunc p H u := Eventually.of_forall (trunc_pos _ _ _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm hz (integral_nonneg_of_ae hn))
  filter_upwards [he] with x hx
  by_contra! h
  exact (rpow_pos_of_pos (lt_max_of_lt_left (sub_pos.mpr h)) p).ne' hx

theorem decay (hp : 1 < p) (hσ : 0 < σ) (hr : 0 < r)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hH : 0 < H) (hT : δ * Tail μ p σ u o r ≤ H)
    (hu : Space μ p (dim E+σ) u) (hg : Integrable (gain p (dim E+σ)) μ)
    (hK : Upper μ (dim E+σ) Λ K) (hs : ∀ x y, K y x = K x y)
    (hl : 0 < l) (hL : ∀ᵐ z ∂μ.prod μ, l * radial (dim E+σ) (z.1-z.2) ≤ K z.1 z.2)
    (hw : Subsolution μ Ω p (dim E+σ) K u) (hΩ : ball o r ⊆ Ω)
    {q C : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hC : 0 < C)
    (hgrowth : ((2:ℝ)^(speed E p σ)) * q^(β E σ) ≤ 1)
    (hsmall : coeff μ p σ l Λ * 8^(speed E p σ) * δ^(-(p-1)) *
      (((δ^((p-1)/(p*β E σ))/C)^p)^(β E σ)) ≤ q)
    (hstart : C * δ^(-((p-1)/(p*β E σ))) * mean μ u p o r ≤ H) :
    ∀ᵐ x ∂μ.restrict (ball o (r/2)), u x ≤ H := by
  let Y := fun j => Iter μ u o p r H (radius r j) (level H j)
  have hn := dim_pos (E := E)
  have hp' := zero_lt_one.trans hp
  have hβ : 0 < β E σ := div_pos hσ hn
  have h₀ := hδ.1
  have hA := coeff_pos μ hp σ hl hK.constant
  have hN := normal_pos μ p hr hH
  have hY (j : ℕ) : 0 ≤ Y j := div_nonneg (integral_nonneg (trunc_pos _ _ _)) hN.le
  have hstep (j : ℕ) : Y (j+1) ≤
      coeff μ p σ l Λ * 8^(speed E p σ) * δ^(-(p-1)) *
      ((2:ℝ)^(speed E p σ))^j * Y j * (Y j)^(β E σ) := by
    have hb := radii hr j
    have hk := levels hH j
    have hd : 1 ≤ scale j := (by norm_num : (1:ℝ) ≤ 8).trans (eight j)
    have h := next_level hp hσ hr hb.1 hb.2.1 hd hk.1 hH hδ hT hu hg hK hs hl hL hw
      ((ball_subset_ball hb.2.1).trans hΩ) hk.2.2
    unfold Y
    rw [hb.2.2]
    exact h.trans_eq (by rw [scale_power]; ring)
  have hlim := (LevelIteration.superlinear (by positivity) (by positivity)
    (by positivity) hq.1 hq.2 hβ hgrowth hsmall hY
      (initial hp' hr hH hC hδ.1 hstart) hstep).2
  have hlim' : Tendsto (fun j => Y j * normal μ p r H) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const (normal μ p r H)
  apply vanish hp' hu hH.le
  apply ge_of_tendsto hlim'
  refine Eventually.of_forall fun j => ?_
  unfold Y Iter
  rw [div_mul_cancel₀ _ hN.ne']
  exact moment_le hp' hu (levels hH j).1 (levels hH j).2.1
    (ball_subset_ball (radii hr j).1)

/-- Uniform estimate. C is chosen before the domain, kernel, solution,
ball, and interpolation parameter. Lebesgue measure gives the standard
normalization of the Lp mean. -/
theorem interior (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (hs : s ∈ Ioo (0:ℝ) 1)
    (hl : 0 < l) (hΛ : 0 ≤ Λ) :
    ∃ C > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (r δ : ℝ),
      0 < r → ball o r ⊆ Ω → δ ∈ Ioc (0:ℝ) 1 →
      Space μ p (order E s p) u → Subsolution μ Ω p (order E s p) K u →
      Upper μ (order E s p) Λ K → (∀ x y, K y x = K x y) →
      (∀ᵐ z ∂μ.prod μ, l * radial (order E s p) (z.1-z.2) ≤ K z.1 z.2) →
      ∀ᵐ x ∂μ.restrict (ball o (r/2)),
        u x ≤ δ * Tail μ p (s*p) u o r +
          C * δ^(-((p-1)*dim E/(s*p^2))) * mean μ u p o r := by
  let σ := s*p
  have hp' := zero_lt_one.trans hp
  have hσ : 0 < σ := mul_pos hs.1 hp'
  have hn := dim_pos (E := E)
  have hβ : 0 < β E σ := div_pos hσ hn
  have hA := coeff_pos μ hp σ hl hΛ
  obtain ⟨C,hC,q,hq,hgrowth,hsmall⟩ := barrier
    (show 0 < coeff μ p σ l Λ * 8^(speed E p σ) by positivity)
    (show 0 < (2:ℝ)^(speed E p σ) by positivity) hβ hp
  refine ⟨C,hC,?_⟩
  intro Ω K u o r δ hr hΩ hδ hu hw hK hsym hL
  have hδ₀ := hδ.1
  have hexp : (p-1)*dim E/(s*p^2) = (p-1)/(p*β E σ) := by
    unfold β σ
    have hs₀ := hs.1
    field_simp
  rw [hexp]
  let H := δ * Tail μ p σ u o r + C * δ^(-((p-1)/(p*β E σ))) * mean μ u p o r
  have hT := tail_nonneg μ p σ u o hr
  have hM := mean_nn μ u p o hr
  have h₁ : δ * Tail μ p σ u o r ≤ H := le_add_of_nonneg_right (by positivity)
  have h₂ : C * δ^(-((p-1)/(p*β E σ))) * mean μ u p o r ≤ H :=
    le_add_of_nonneg_left (by positivity)
  have hH : 0 ≤ H := (mul_nonneg hδ.1.le hT).trans h₁
  change ∀ᵐ x ∂μ.restrict (ball o (r/2)), u x ≤ H
  rcases hH.eq_or_lt with he|he
  · have h₃ : mean μ u p o r = 0 := by
      by_contra h
      have hm := lt_of_le_of_ne hM (Ne.symm h)
      exact (show 0 < H from lt_of_lt_of_le (by positivity) h₂).ne' he.symm
    have h₄ := mean_pow μ u hp' o hr
    rw [h₃,zero_rpow hp'.ne'] at h₄
    have h₅ := (div_le_iff₀ (base_pos μ hr)).mp h₄.symm.le
    rw [zero_mul] at h₅
    apply vanish hp' hu hH
    exact (moment_le hp' hu le_rfl hH (ball_subset_ball (by linarith : r/2 ≤ r))).trans h₅
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ)
      (add_lt_add_right (mul_lt_of_lt_one_left hp' hs.2) _)
  exact decay hp hσ hr hδ he h₁ hu hg hK hsym hl hL hw hΩ hq hC
    hgrowth (hsmall δ hδ.1) h₂

theorem mean_eq (μ : Measure E) [μ.IsAddHaarMeasure] (u : E → ℝ)
    (p : ℝ) (o : E) (hr : 0 < r) :
    mean μ u p o r =
      ((∫ x in ball o r, max (u x) 0 ^ p ∂μ) / μ.real (ball o r))^p⁻¹ := by
  rw [mean,base_eq μ o hr]
  simp only [moment,trunc,clip,sub_zero]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedSpace ℝ E] in
theorem compare {x y : E} (hl : 0 < l) (ha : 0 < a)
    (h : l ≤ K x y * ‖x-y‖^a ∧ K x y * ‖x-y‖^a ≤ Λ) :
    l * radial a (x-y) ≤ K x y ∧ K x y ≤ Λ * radial a (x-y) := by
  have hs : 0 < ‖x-y‖ := by
    rcases (norm_nonneg (x-y)).eq_or_lt with hz|hz
    · have bad := hl.trans_le h.1
      rw [← hz,zero_rpow ha.ne',mul_zero] at bad
      exact (lt_irrefl _ bad).elim
    exact hz
  have hh := rpow_pos_of_pos hs a
  rw [radial,rpow_neg hs.le,← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_iff₀ hh,le_div_iff₀ hh]
  exact h

-- claim: E1-t1-1@1
/-- Theorem 1.1, estimate (1.6), with the kernel bounds (2.1).
The conclusion is the essential upper bound on the half ball.
The constant is uniform over all allowed domains, kernels, weak
subsolutions, balls and interpolation parameters. For the paper
take E = ℝⁿ with its Euclidean norm and μ = Lebesgue measure. -/
theorem boundedness (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (hΛ : l ≤ Λ) :
    ∃ C > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (r δ : ℝ),
      0 < r → ball o r ⊆ Ω → δ ∈ Ioc (0:ℝ) 1 →
      Space μ p (order E s p) u → Subsolution μ Ω p (order E s p) K u →
      Measurable (fun z : E × E => K z.1 z.2) →
      (∀ x y, 0 ≤ K x y) → (∀ x y, K y x = K x y) →
      (∀ᵐ z ∂μ.prod μ, l ≤ K z.1 z.2 * ‖z.1-z.2‖^(order E s p) ∧
        K z.1 z.2 * ‖z.1-z.2‖^(order E s p) ≤ Λ) →
      ∀ᵐ x ∂μ.restrict (ball o (r/2)),
        u x ≤ δ * Tail μ p (s*p) u o r +
          C * δ^(-((p-1)*dim E/(s*p^2))) *
          ((∫ y in ball o r, max (u y) 0 ^ p ∂μ) / μ.real (ball o r))^p⁻¹ := by
  obtain ⟨C,hC,h⟩ := interior μ hp hs hl (hl.le.trans hΛ)
  refine ⟨C,hC,?_⟩
  intro Ω K u o r δ hr hΩ hδ hu hw hm hn hsym hb
  have ha : 0 < order E s p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (mul_pos hs.1 (zero_lt_one.trans hp))
  have hK : Upper μ (order E s p) Λ K :=
    ⟨hl.le.trans hΛ,hm,hn,hb.mono fun _ hxy => (compare hl ha hxy).2⟩
  have he := h Ω K u o r δ hr hΩ hδ hu hw hK hsym
    (hb.mono fun _ hxy => (compare hl ha hxy).1)
  rwa [mean_eq μ u p o hr] at he

#print axioms boundedness

end NonLocalLib.Application.E1Interior
