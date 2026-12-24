module

public import NonLocalLib.Application.E1InteriorEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E1 · The superlinear recurrence, including sp ≥ n

Di Castro, Kuusi and Palatucci (2016), Theorem 1.1, §4.
The normalized quantity is the mean of the p-th power divided
by the p-th power of the final level. Thus the gain is σ/n for
σ = sp, regardless of the position of σ relative to n.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1InteriorStep
open MeasureTheory Real Filter Set Metric NonLocalLib.Kernel E12Energy E1InteriorSupport
open Caccioppoli PowerTest E1InteriorCutoff E1InteriorEnergy E6Coercivity
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {u φ : E → ℝ} {K : E → E → ℝ}
    {p σ Λ l r b t k k' d H δ : ℝ} {o : E}

def β (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : ℝ) :=
  σ / dim E

def speed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p σ : ℝ) :=
  dim E + σ + (p-1) + p * β E σ

def normal (μ : Measure E) (p r H : ℝ) :=
  unitVol μ * r^(dim E) * H^p

def coeff (μ : Measure E) (p σ l Λ : ℝ) :=
  (2 / (unitVol μ*l) * prefactor μ p (dim E+σ) σ Λ + 1) * 2^(β E σ)

omit [BorelSpace E] [Nontrivial E] in
theorem coeff_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (σ : ℝ)
    (hl : 0 < l) (hΛ : 0 ≤ Λ) : 0 < coeff μ p σ l Λ := by
  have h := prefactor_nn μ hp (dim E+σ) σ hΛ
  have := unit_pos μ
  unfold coeff
  positivity

omit [BorelSpace E] [Nontrivial E] in
theorem normal_pos (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ) (hr : 0 < r) (hH : 0 < H) :
    0 < normal μ p r H := by
  have := unit_pos μ
  unfold normal
  positivity

def Iter (μ : Measure E) (u : E → ℝ) (o : E) (p r H b k : ℝ) :=
  moment μ (ball o b) p k u / normal μ p r H

theorem next_level (hp : 1 < p) (hσ : 0 < σ) (hr : 0 < r)
    (hb : r/2 ≤ b) (hb' : b ≤ r) (hd : 1 ≤ d)
    (hk : 0 ≤ k) (hH : 0 < H) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hT : δ * Tail μ p σ u o r ≤ H)
    (hu : Space μ p (dim E+σ) u) (hg : Integrable (gain p (dim E+σ)) μ)
    (hK : Upper μ (dim E+σ) Λ K) (hs : ∀ x y, K y x = K x y)
    (hl : 0 < l) (hL : ∀ᵐ z ∂μ.prod μ, l * radial (dim E+σ) (z.1-z.2) ≤ K z.1 z.2)
    (hw : Subsolution μ Ω p (dim E+σ) K u) (hΩ : ball o b ⊆ Ω)
    (hk' : k + H/d ≤ k') :
    let Y := Iter μ u o p r H b k
    Iter μ u o p r H (b-2*(r/d)) k' ≤
      coeff μ p σ l Λ * d^(speed E p σ) * δ^(-(p-1)) * Y * Y^(β E σ) := by
  let Y := Iter μ u o p r H b k
  let J := moment μ (ball o b) p k u
  let N := normal μ p r H
  let D := d^(dim E+σ+(p-1)) * δ^(-(p-1)) * r^(-σ)
  let C := prefactor μ p (dim E+σ) σ Λ
  let A := 2 / (unitVol μ*l)
  let g := r/d
  let q := H/d
  let t := k + q
  let B := ball o b
  let B' := ball o (b-2*g)
  let ν := μ.restrict B
  let ψ := hat o b g
  let v := product (above u t) ψ
  let F := localized p (above u t) ψ K
  have hn := dim_pos (E := E)
  have hn' : 1 ≤ dim E := by
    unfold dim
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hp' := zero_lt_one.trans hp
  have hd' := zero_lt_one.trans_le hd
  have hδ₀ := hδ.1
  have hg' : 0 < g := div_pos hr hd'
  have hq : 0 < q := div_pos hH hd'
  have ht : k ≤ t := le_add_of_nonneg_right hq.le
  have hN : 0 < N := normal_pos μ p hr hH
  have hC := coeff_pos μ hp σ hl hK.constant
  have hJ : 0 ≤ J := integral_nonneg (trunc_pos _ _ _)
  have hY : 0 ≤ Y := div_nonneg hJ hN.le
  have hB : B' ⊆ B := ball_subset_ball (sub_le_self _ (by positivity))
  change moment μ B' p k' u / N ≤
    coeff μ p σ l Λ * d^(speed E p σ) * δ^(-(p-1)) * Y * Y^(β E σ)
  rcases hJ.eq_or_lt with hz|hz
  · have h₀ : moment μ B' p k' u ≤ 0 :=
      (moment_le hp' hu hk (ht.trans hk') hB).trans_eq hz.symm
    exact (div_nonpos_of_nonpos_of_nonneg h₀ hN.le).trans (by positivity)
  have hY' : 0 < Y := div_pos hz hN
  have hc := ramp o b hg'
  have ha : 1 ≤ dim E+σ := hn'.trans (le_add_of_nonneg_right hσ.le)
  obtain ⟨hF,hE⟩ := energy hp hσ ha hr hb hb' hd hk hH hδ hT hu hg hK hs hw hΩ hc
    (show t = k + H/d from rfl)
  have hF' (z : E × E) : 0 ≤ F z := mul_nonneg (hK.pos _ _) (rpow_nonneg (abs_nonneg _) _)
  have hlow : ∀ᵐ z ∂ν.prod ν, l * density p (dim E+σ) v z ≤ F z := by
    unfold ν
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_of_ae hL] with z hz'
    rw [density,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz' (rpow_nonneg (abs_nonneg _) _)
  have hzero (x : E) (h : trunc p k u x < q^p) : v x = 0 := by
    have hx : u x-k ≤ q := by
      by_contra! he
      exact not_lt_of_ge (rpow_le_rpow hq.le (he.le.trans (le_max_left _ _)) hp'.le) h
    have h₀ : u x ≤ t := by unfold t; linarith only [hx]
    simp only [v,product,above,clip,max_eq_right (sub_nonpos.mpr h₀),zero_mul]
  have hv (x : E) : |v x|^p ≤ trunc p k u x := by
    have hv' : 0 ≤ v x := mul_nonneg (nonneg _) (hc.pos _)
    rw [abs_of_nonneg hv']
    exact (rpow_le_rpow hv' (mul_le_of_le_one_right (nonneg _) (hc.top x))
      hp'.le).trans (trunc_mono hp' ht u x)
  have hgap (x : E) (hx : v x ≠ 0) : closedBall x g ⊆ B :=
    hc.innerGap x (fun he => hx (by change clip (above u t x) * hat o b g x = 0; rw [he,mul_zero]))
  have hvi : Integrable (fun x => |v x|^p) μ := by
    have hm : Measurable v := hc.cut.product_meas (hu.measurable.sub measurable_const)
    refine (trunc_int hp' hu hk).mono'
      ((continuous_abs.measurable.comp hm).pow_const _).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact hv x
  have hnext : moment μ B' p k' u ≤ ∫ x in B, |v x|^p ∂μ := by
    apply (integral_mono_ae (trunc_int hp' hu (hk.trans (ht.trans hk'))).restrict
      hvi.restrict ?_).trans
    · exact setIntegral_mono_set hvi.integrableOn
        (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall hB)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have he : v x = clip (u x-t) := by
      change clip (u x-t) * ψ x = _
      rw [show ψ x = 1 from hc.inner x hx,mul_one]
    rw [he,abs_of_nonneg (nonneg _)]
    exact trunc_mono hp' hk' u x
  let R := r * (2*d^p*Y)^((dim E)⁻¹)
  have hR : 0 < R := by unfold R; positivity
  have he : 2 * J = unitVol μ * R^(dim E) * q^p := by
    unfold R q
    rw [mul_rpow hr.le (by positivity),← rpow_mul (by positivity),
      inv_mul_cancel₀ hn.ne',rpow_one,div_rpow hH.le hd'.le]
    change 2 * J = unitVol μ * (r^(dim E)*(2*d^p*(J/N))) * (H^p / d^p)
    unfold N normal
    have := unit_pos μ
    field_simp
  have hsup := E1InteriorSupport.support hp' hσ hR (rpow_pos_of_pos hq _) hl hg'
    (trunc_pos _ _ _ ) hzero hv hgap hF' hlow (trunc_int hp' hu hk).restrict
    hvi.restrict hF he
  have hD : g^(-σ) ≤ D := by
    unfold g D
    rw [div_rpow hr.le hd'.le,rpow_neg hd'.le,div_inv_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (rpow_le_rpow_of_exponent_le hd (show σ ≤ dim E+σ+(p-1) by linarith))
    apply le_mul_of_one_le_right (by positivity)
    rw [rpow_neg hδ₀.le,← one_div,le_div_iff₀ (rpow_pos_of_pos hδ₀ _),one_mul]
    exact rpow_le_one hδ.1.le hδ.2 (sub_nonneg.mpr hp.le)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (mul_nonneg (unit_pos μ).le hl.le)
  have hupper : moment μ B' p k' u ≤ R^σ * ((A*C+1)*D*J) := by
    apply (hnext.trans hsup).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (add_le_add (mul_le_mul_of_nonneg_left hE hA)
      (mul_le_mul_of_nonneg_right hD hJ)).trans_eq
    unfold D
    dsimp only [C,J,A]
    ring
  have hRσ : R^σ = r^σ * (2^(β E σ) * d^(p*β E σ) * Y^(β E σ)) := by
    unfold R
    rw [mul_rpow hr.le (by positivity),← rpow_mul (by positivity),
      show (dim E)⁻¹ * σ = β E σ by unfold β; ring,
      mul_rpow (by positivity) hY,mul_rpow (by norm_num) (by positivity),
      ← rpow_mul hd'.le]
  apply (div_le_div_of_nonneg_right hupper hN.le).trans_eq
  rw [hRσ]
  change _ = ((A*C+1)*2^(β E σ)) * d^(speed E p σ) * δ^(-(p-1)) * (J/N) * Y^(β E σ)
  have hs' : d^(speed E p σ) = d^(dim E+σ+(p-1)) * d^(p*β E σ) := by
    unfold speed
    rw [rpow_add hd']
  unfold D
  rw [hs',rpow_neg hr.le]
  have := rpow_pos_of_pos hr σ
  field_simp

#print axioms next_level

end NonLocalLib.Application.E1InteriorStep
