module

public import NonLocalLib.Application.E6FurtherConservation
public import NonLocalLib.Application.E6FurtherSmoothing
public import NonLocalLib.Application.E6TraceXEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Lp estimates, conservation and finite extinction

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
PDF pp. 5–7. The p-moment includes arbitrary signed data. The estimate
for p = ∞ follows by passing the exact cap through the Euler limit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E6StepIteration E6StepRows E6SmoothingEuler
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Continue E6Continue.Spectral E6Conservation
open scoped NNReal ENNReal RealInnerProductSpace

/-! ## E6 · Lp contraction including the essential supremum -/

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m h : ℝ} {q : ℝ≥0∞} {J : Resolver μ} {T : ContractiveExtension.Flow (bounded μ)}

theorem moment_formula (hq : 1 ≤ q) (ht : q ≠ ⊤) (v : bounded μ) :
    eLpNorm (⇑v.val) q μ = (ENNReal.ofReal (mass μ q.toReal v.val)) ^ (1/q.toReal) := by
  have hp : 1 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono ht hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hq).ne' ht
      (Lp.aestronglyMeasurable _),mass,ofReal_integral_eq_lintegral_ofReal
        (initial_finite hp v) (Eventually.of_forall fun _ => by positivity)]
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]

theorem step_norm (hm : 0 < m) (hJ : Stationary μ κ m J) (hh : 0 < h)
    (hq : 1 ≤ q) (v : bounded μ) (n : ℕ) :
    eLpNorm (⇑((J h)^[n] v).val) q μ ≤ eLpNorm (⇑v.val) q μ := by
  by_cases ht : q = ⊤
  · subst q
    let B := eLpNorm (⇑v.val) ⊤ μ
    have hB : B ≠ ⊤ := v.property.eLpNorm_lt_top.ne
    have hv : Cap μ v.val B.toReal := by
      unfold B at hB ⊢
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at hB ⊢
      filter_upwards [ae_le_eLpNormEssSup (f:=⇑v.val) (μ:=μ)] with x hx
      simpa only [toReal_eNorm,Real.norm_eq_abs] using ENNReal.toReal_mono hB hx
    have hh' := E6EulerConvergence.cap hm hJ hh v ENNReal.toReal_nonneg hv n
    change _ ≤ B
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),← ENNReal.ofReal_toReal hB]
    apply eLpNormEssSup_le_of_ae_bound
    simpa only [Real.norm_eq_abs, Cap] using hh'
  have hp : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono ht hq
  rw [moment_formula hq ht,moment_formula hq ht]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (moments hJ hm hp hh v n))
    (by positivity)

theorem norm_closed {g : ℕ → Lp ℝ 1 μ} {u : Lp ℝ 1 μ} {B : ℝ≥0∞}
    (h : Tendsto g atTop (𝓝 u)) (hb : ∀ n, eLpNorm (⇑(g n)) q μ ≤ B) :
    eLpNorm (⇑u) q μ ≤ B := by
  obtain ⟨s,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  exact Lp.eLpNorm_le_of_ae_tendsto (f:=fun n => ⇑(g (s n)))
    (Eventually.of_forall fun n => hb (s n))
    (fun _ => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) he

theorem flow_norm (hm : 0 < m) (hT : BoundedFlow κ m J T) (hq : 1 ≤ q)
    (f : Lp ℝ 1 μ) (s : ℝ≥0) (hs : 0 < s) :
    eLpNorm (⇑(T.evolve s f)) q μ ≤ eLpNorm (⇑f) q μ := by
  obtain ⟨g,hg,hg'⟩ := E6Continue.truncate f
  have he : Tendsto (fun n => (T.run s (g n)).val) atTop (𝓝 (T.evolve s f)) :=
    (T.uniform hg).tendsto_at s
  apply norm_closed he
  intro i
  refine le_trans ?_ (eLpNorm_mono_ae (Lp.aestronglyMeasurable (g i).val)
    (by simpa only [Real.norm_eq_abs] using hg' i))
  apply norm_closed (hT.limit (g i) s hs)
  intro n
  exact step_norm hm hT.equation (E6EulerGrid.width_pos hs n) hq (g i) (n+1)

#print axioms flow_norm

end

/-! ## E6 · The full smoothing estimate -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m p c : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)}
    {T : ContractiveExtension.Flow (bounded (volume : Measure E))}
    {s t : ℝ≥0}

abbrev mStar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : ℝ) :=
  max ((finrank ℝ E:ℝ)-σ) 0 / (finrank ℝ E:ℝ)

abbrev pStar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m σ : ℝ) :=
  (1-m)*(finrank ℝ E:ℝ)/σ

def rateC (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (m σ p : ℝ) :=
  E6StepIteration.scale (volume : Measure E) m p σ (coefficient E σ)

def envelope (m σ p : ℝ) (f : State E) (t : ℝ≥0) :=
  rateC E m σ p * (t:ℝ)^(-gammaP E m σ p) *
    normP volume p f ^ (deltaP E m σ p)

theorem nonincreasing (hm : 0 < m) (hu : FourierWeak hσ m f U)
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hst : s ≤ t) :
    eLpNorm (⇑(U t)) q volume ≤ eLpNorm (⇑(U s)) q volume := by
  rcases hst.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ
    (coefficient_pos (E:=E) hσ) hm
  have hi : U t = T.evolve (t-s) (U s) := by
    rw [hu.identify hm hT t,hu.identify hm hT s,← T.add,tsub_add_cancel_of_le h.le]
  rw [hi]
  exact flow_norm hm hT hq _ _ (tsub_pos_of_lt h)

theorem gamma_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m σ p : ℝ) :
    gammaP E m σ p = (decay E m p σ)⁻¹ := by
  unfold gammaP decay ratio
  ring

theorem delta_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m σ p : ℝ) :
    deltaP E m σ p = p * ratio E σ * (decay E m p σ)⁻¹ := by
  unfold deltaP
  rw [gamma_eq]
  unfold ratio
  ring

theorem rateC_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hp : pStar E m σ < p) :
    0 < rateC E m σ p :=
  E6StepIteration.scale_pos (volume : Measure E) hm (coefficient_pos (E:=E) hσ) (exponent_pos E hσ.1 hp)

theorem envelope_nonneg (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hp : pStar E m σ < p) (f : State E) (t : ℝ≥0) :
    0 ≤ envelope m σ p f t := by
  have := rateC_pos E hσ hm hp
  have h : 0 ≤ mass volume p f := integral_nonneg (fun _ => by positivity)
  unfold envelope normP
  positivity

theorem envelope_le (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hp : pStar E m σ < p) (f : State E) (hs : 0 < s) (hst : s ≤ t) :
    envelope m σ p f t ≤ envelope m σ p f s := by
  have h : 0 ≤ mass volume p f := integral_nonneg (fun _ => by positivity)
  have hg : 0 < gammaP E m σ p := by
    rw [gamma_eq]
    exact inv_pos.mpr (exponent_pos E hσ.1 hp)
  unfold envelope normP
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<s from hs)
        (show (s:ℝ) ≤ t from hst) (neg_nonpos.mpr hg.le)) (rateC_pos E hσ hm hp).le)
    (by positivity)

theorem formula21 (hm : 0 < m) (hu : FourierWeak hσ m f U)
    (hp : 1 ≤ p) (hp' : pStar E m σ < p) (hi : Integrable (fun x => |f x|^p))
    (ht : 0 < t) :
    eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal (envelope m σ p f t) := by
  have hc := coefficient_pos (E:=E) hσ
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ hc hm
  rw [hu.identify hm hT t,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply eLpNormEssSup_le_of_ae_bound
  have hb := regularize hσ hm hc hT hp (exponent_pos E hσ.1 hp') hi ht
  simpa only [envelope,rateC,gamma_eq,delta_eq,Real.norm_eq_abs,Cap] using hb

#print axioms nonincreasing
#print axioms formula21

end

/-! ## E6 · Mass and finite extinction -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m p c : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)}
    {T : ContractiveExtension.Flow (bounded (volume : Measure E))}
    {s t : ℝ≥0}

theorem mass_all (hm : 0 < m) (hm' : mStar E σ ≤ m)
    (hu : FourierWeak hσ m f U) (t : ℝ≥0) :
    (∫ x, U t x) = ∫ x, f x := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with h|ht
  · rw [← h,hu.initial]
  exact mass_conservation hσ hm hm' hu ht

theorem no_restart (hm : 0 < m) (hu : FourierWeak hσ m f U)
    (hst : s ≤ t) (hs : U s = 0) : U t = 0 := by
  have h := nonincreasing hm hu 1 le_rfl hst
  rw [hs] at h
  apply norm_eq_zero.mp
  rw [Lp.norm_def]
  exact le_antisymm (by
    have h' : eLpNorm (⇑(U t)) 1 volume ≤ 0 := by
      refine h.trans_eq ?_
      rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),eLpNorm_zero]
    rw [le_antisymm h' (show (0:ℝ≥0∞) ≤ _ from bot_le),ENNReal.toReal_zero]) ENNReal.toReal_nonneg

theorem subcritical (hm : 0 < m) (hm' : m < mStar E σ)
    (hf : InitialData m σ f) (hu : FourierWeak hσ m f U) :
    ∃ τ > (0:ℝ≥0), ∀ t ≥ τ, U t = 0 := by
  let d := (finrank ℝ E:ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast (finrank_pos (R:=ℝ) (M:=E))
  have h : m*d < d-σ :=
    (lt_max_iff.mp ((lt_div_iff₀ hd).mp hm')).resolve_right (mul_pos hm hd).not_gt
  have hN : σ < d := by linarith only [h,mul_pos hm hd]
  have hq : 1 < pStar E m σ := (lt_div_iff₀ hσ.1).mpr (by
    change 1 * σ < (1-m)*d
    linarith only [h])
  have hc := coefficient_pos (E:=E) hσ
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ hc hm
  obtain ⟨p,hp,hβ,hi⟩ := choose_p hσ.1 hm (data_admissible hf)
  have hb := regularize hσ hm hc hT hp hβ hi (s:=1) one_pos
  have hi' := finite_power hq.le (L1.integrable_coeFn _) hb
  obtain ⟨τ,hτ,he⟩ := flow_extinction hσ hm hN hq rfl hT hi'
  refine ⟨τ+1,by positivity,?_⟩
  intro t ht
  have ht' := (le_add_of_nonneg_left hτ.le).trans ht
  have hi'' : U t = T.evolve (t-1) (T.evolve 1 f) := by
    rw [hu.identify hm hT t,← T.add,tsub_add_cancel_of_le ht']
  rw [hi'']
  exact Lp.ext ((he (t-1) ((le_tsub_iff_right ht').mpr ht)).trans (Lp.coeFn_zero _ _ _).symm)

#print axioms mass_all
#print axioms no_restart
#print axioms subcritical

end

end NonLocalLib.Application.E6Fifth
