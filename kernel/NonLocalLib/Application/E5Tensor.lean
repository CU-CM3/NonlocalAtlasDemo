module

public import NonLocalLib.Application.E6Conservation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# E5 · Mass of weak energy solutions via the harmonic extension

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010),
Theorem 5.1, pp. 15–16. Use the endpoint form of (2.3), reflecting
the extension evenly in y and halving its weight on the doubled space.
This lets us work with arbitrary ambient smooth compact tests.

The Poisson extension on p. 13 is specified by its action on continuous
compact tests. At unit height its measure is 2P. At height y it averages
the pressure over shifts y • ξ. For the Poisson kernel symmetry handles
negative y. We do not derive this representation from abstract trace theory.

The proof obtains the weak second-derivative identity, bounds its Poisson
average in L¹ and L∞ by translation invariance, and proves exact dilation.
The argument for the endpoint cutoff then uses E6Mass. No sign hypothesis,
mass bound uniform in time, or decay of an error term is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Tensor
open Real MeasureTheory Set Metric Filter Topology NonLocalLib.Kernel Module
open NonLocalLib.Kernel.Cutoff E6Conservation
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {R m : ℝ} {v : ι → E × ℝ} {φ L : E × ℝ → ℝ}

def lap (v : ι → E × ℝ) (φ : E × ℝ → ℝ) (x : E × ℝ) :=
  ∑ i, fderiv ℝ (fderiv ℝ φ) x (v i) (v i)

theorem lap_reg (v : ι → E × ℝ) (hφ : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ) :
    Continuous (lap v φ) ∧ HasCompactSupport (lap v φ) := by
  let f := fun B : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ => ∑ i, B (v i) (v i)
  have h : Continuous f := by unfold f; fun_prop
  have hf : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  exact ⟨h.comp (hf.continuous_fderiv one_ne_zero),
    ((hk.fderiv ℝ).fderiv ℝ).comp_left (g := f) (by simp [f])⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ P : Measure E} [μ.IsAddHaarMeasure] [IsFiniteMeasure P]

def sweep (P : Measure E) (L : E × ℝ → ℝ) (x : E) :=
  ∫ y : ℝ, ∫ ξ, L (x+y • ξ,y) ∂P

theorem sweep_bounds (μ P : Measure E) [μ.IsAddHaarMeasure] [IsFiniteMeasure P]
    (hc : Continuous L) (hk : HasCompactSupport L) :
    Integrable (sweep P L) μ ∧ ∃ C, ∀ x, |sweep P L x| ≤ C := by
  let F := fun z : (ℝ × E) × E => L (z.2+z.1.1 • z.1.2,z.1.1)
  have hm : Measurable F := by unfold F; fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := μ.prod volume) hk
  have h : Integrable F (((volume : Measure ℝ).prod P).prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi.prod_left_ae] with p hp
      exact hp.comp_add_right (p.1 • p.2)
    · have hg := hi.norm.integral_prod_right.comp_fst P
      refine hg.congr (Eventually.of_forall fun p => ?_)
      exact (integral_add_right_eq_self (μ := μ) (fun t => ‖L (t,p.1)‖) (p.1 • p.2)).symm
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  let S := Prod.snd '' (tsupport L)
  have hs : IsCompact S := IsCompact.image hk continuous_snd
  let g := S.indicator (fun _ : ℝ => C)
  have hg : Integrable g volume :=
    (integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.measurableSet
  have hle (x : E) (p : ℝ × E) : ‖F (p,x)‖ ≤ g p.1 := by
    by_cases hS : p.1 ∈ S
    · rw [show g p.1 = C from indicator_of_mem hS _]
      exact hC _
    have hz : L (x+p.1 • p.2,p.1) = 0 := by
      by_contra h'
      exact hS ⟨_,subset_tsupport _ h',rfl⟩
    simp [F,hz,g,hS]
  have hp (x : E) : Integrable (fun p => F (p,x)) ((volume : Measure ℝ).prod P) :=
    (hg.comp_fst P).mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (hle x))
  have he (x : E) : sweep P L x = ∫ p, F (p,x) ∂(volume : Measure ℝ).prod P :=
    (integral_prod _ (hp x)).symm
  refine ⟨by simpa only [funext he] using h.integral_prod_right, ?_⟩
  refine ⟨(∫ p : ℝ × E, g p.1 ∂(volume : Measure ℝ).prod P), fun x => ?_⟩
  rw [he,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hg.comp_fst P) (Eventually.of_forall (hle x))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem lap_scale (v : ι → E × ℝ) (hφ : ContDiff ℝ 2 φ) (R : ℝ) (x : E × ℝ) :
    lap v (scale R φ) x = R⁻¹ * (R⁻¹ * lap v φ (R⁻¹ • x)) := by
  have hφ' : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hd := hφ'.differentiable one_ne_zero
  have h : DifferentiableAt ℝ (fun t => fderiv ℝ φ (R⁻¹ • t)) x :=
    (hd _).comp x (show DifferentiableAt ℝ (fun t : E × ℝ => R⁻¹ • t) x by fun_prop)
  have h1 : fderiv ℝ (scale R φ) = R⁻¹ • (fun t => fderiv ℝ φ (R⁻¹ • t)) :=
    funext fun _ => fderiv_comp_smul _
  unfold lap
  rw [h1,fderiv_const_smul h,fderiv_comp_smul]
  simp only [Finset.mul_sum]
  rfl

omit [IsFiniteMeasure P] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem sweep_scale (hR : 0 < R) (hφ : ContDiff ℝ 2 φ) (P : Measure E) (x : E) :
    sweep P (lap v (scale R φ)) x =
      R^(-(1:ℝ)) * sweep P (lap v φ) (R⁻¹ • x) := by
  let g (y : ℝ) := ∫ ξ, lap v φ (R⁻¹ • x + y • ξ,y) ∂P
  have hh (y : ℝ) : (∫ ξ, lap v (scale R φ) (x+y • ξ,y) ∂P) =
      R⁻¹ * (R⁻¹ * g (R⁻¹ • y)) := by
    unfold g
    simp only [lap_scale v hφ,Prod.smul_mk,smul_add,smul_smul,smul_eq_mul,integral_const_mul]
  unfold sweep
  simp_rw [hh]
  rw [integral_const_mul,integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume g hR.le,finrank_self,pow_one,
    smul_eq_mul,inv_mul_cancel_left₀ hR.ne',rpow_neg_one]

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {u f : E → ℝ} {F : E × Y → ℝ}

def restriction (φ : E × ℝ → ℝ) (x : E) := φ (x,0)

/-- Integrated weak equation, in the Poisson representation of the
harmonic extension. Test with the even part of an arbitrary test on
the doubled space. The measure P is half the unit Poisson distribution. -/
def Extension (μ P : Measure E) (ν : Measure Y) (m : ℝ) (v : ι → E × ℝ)
    (f u : E → ℝ) (F : E × Y → ℝ) : Prop :=
  ∀ ψ : E × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, (u x-f x)*restriction ψ x ∂μ) =
      ∫ z, signed m (F z) * sweep P (lap v ψ) z.1 ∂μ.prod ν

omit [BorelSpace E] [μ.IsAddHaarMeasure] [IsFiniteMeasure P] [IsFiniteMeasure ν] in
theorem bound (he : Extension μ P ν m v f u F) (β : ContDiffBump (0:E × ℝ)) (n : ℕ) :
    |change μ (fun n => scale (radius n) (restriction β)) u f n| ≤
      ∫ z, |F z| ^ m * dilate 1 (radius n) (sweep P (lap v β)) z.1 ∂μ.prod ν := by
  have hR := zero_lt_one.trans_le (radius_ge n)
  have hs : ContDiff ℝ ∞ (scale (radius n) β) :=
    β.contDiff.comp (show ContDiff ℝ ∞ (fun t : E × ℝ => (radius n)⁻¹ • t) by fun_prop)
  have hk := β.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')
  have h := he _ hs hk
  have heq : scale (radius n) (restriction β) = restriction (scale (radius n) β) := by
    ext x
    simp [scale,restriction]
  rw [change,heq,h,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,signed_abs,sweep_scale hR (β.contDiff (n := 2)),abs_mul,
    abs_of_nonneg (rpow_nonneg hR.le _)]
  rfl

/-- A concrete realization of the two weak equations. On the doubled
space W and G are the reflected harmonic extension and its weak gradient,
each divided by two. The directions v form the Euclidean frame. The
Poisson representation is used in dual form against arbitrary continuous
compact tests. The only property needed of P is finiteness. -/
structure WeakEnergy (μ P : Measure E) (ν : Measure Y) (m : ℝ) (v : ι → E × ℝ)
    (f u : E → ℝ) (F : E × Y → ℝ)
    (W : (E × Y) → ℝ → ℝ) (G : (E × Y) → ℝ → E × ℝ) : Prop where
  weak : ∀ ψ : E × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, (u x-f x)*restriction ψ x ∂μ) =
      -(∫ z, ∫ y, fderiv ℝ ψ (z.1,y) (G z y) ∂volume ∂μ.prod ν)
  gradient : ∀ A : E × ℝ → ((E × ℝ) →L[ℝ] ℝ), ContDiff ℝ 1 A → HasCompactSupport A →
    (∫ z, ∫ y, A (z.1,y) (G z y) ∂volume ∂μ.prod ν) =
    -(∫ z, ∫ y, W z y * (∑ i, fderiv ℝ A (z.1,y) (v i) (v i)) ∂volume ∂μ.prod ν)
  poisson : ∀ L : E × ℝ → ℝ, Continuous L → HasCompactSupport L →
    (∫ z, ∫ y, W z y * L (z.1,y) ∂volume ∂μ.prod ν) =
      ∫ z, signed m (F z) * sweep P L z.1 ∂μ.prod ν

variable {W : E × Y → ℝ → ℝ} {G : E × Y → ℝ → E × ℝ}

omit [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E]
    [IsFiniteMeasure P] [IsFiniteMeasure ν] in
theorem WeakEnergy.extension (h : WeakEnergy μ P ν m v f u F W G) :
    Extension μ P ν m v f u F := by
  intro ψ hd hk
  have h2 : ContDiff ℝ 2 ψ := hd.of_le (by decide)
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := h2.fderiv_right (by norm_num)
  obtain ⟨hL,hK⟩ := lap_reg v h2 hk
  rw [h.weak ψ hd hk,h.gradient _ h1 (hk.fderiv ℝ),neg_neg]
  exact h.poisson (lap v ψ) hL hK

omit [μ.IsAddHaarMeasure] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure ν] in
theorem trace_power (hm : 1 ≤ m) (h : Integrable F (μ.prod ν))
    (hp : Integrable (fun z => (|F z|^m)^2) (μ.prod ν)) :
    Integrable (fun z => |F z|^m) (μ.prod ν) := by
  have hh := zero_le_one.trans hm
  refine (h.abs.add hp).mono'
    ((continuous_rpow_const hh).comp_aestronglyMeasurable h.abs.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun z => ?_
  simp only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  rcases le_total |F z| 1 with h'|h'
  · rcases (abs_nonneg (F z)).eq_or_lt with h0|h0
    · rw [← h0,Real.zero_rpow (zero_lt_one.trans_le hm).ne']
      exact add_nonneg (abs_nonneg _) (sq_nonneg _)
    have ht := rpow_le_rpow_of_exponent_ge h0 h' hm
    rw [rpow_one] at ht
    exact ht.trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (le_self_pow₀ (one_le_rpow h' hh) (by decide : (2:ℕ) ≠ 0)).trans
      (le_add_of_nonneg_left (abs_nonneg _))

-- archived version: E5-t5-1@2
/-- Take ν to be time on (0,t), f and u the data at 0 and t, and F
the boundary solution. The pressure trace is used only when m ≥ 1. -/
theorem mass [Nontrivial E] (hm : 0 < m)
    (hd : ((finrank ℝ E : ℝ)-1) / (finrank ℝ E : ℝ) < m)
    (hf : Integrable f μ) (hu : Integrable u μ) (hF : Integrable F (μ.prod ν))
    (hp : 1 ≤ m → Integrable (fun z => (|F z|^m)^2) (μ.prod ν))
    (he : WeakEnergy μ P ν m v f u F W G) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
  let β : ContDiffBump (0:E × ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩
  have hβ : Exhausts μ (fun n => scale (radius n) (restriction β)) := by
    have hc : Continuous (restriction β) := β.continuous.comp (continuous_id.prodMk continuous_const)
    refine ⟨fun n => ?_,fun n => ?_,?_⟩
    · exact (hc.comp (continuous_const.smul continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => (abs_of_nonneg
        (β.nonneg (x := ((radius n)⁻¹ • x,0)))).trans_le β.le_one
    · refine Eventually.of_forall fun x => ?_
      have h := radius_top.inv_tendsto_atTop.smul_const x
      rw [zero_smul] at h
      have h' := hc.continuousAt.tendsto.comp h
      have hz : restriction β 0 = 1 :=
        β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
      rw [hz] at h'
      exact h'
  obtain ⟨hL,hK⟩ := lap_reg v (β.contDiff (n := 2)) β.hasCompactSupport
  obtain ⟨hi,C,hC⟩ := sweep_bounds μ P hL hK
  rcases lt_or_ge m 1 with h|h
  · have hn : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
    have hd' : (finrank ℝ E : ℝ)*(1-m) ≤ 1 := by linarith [(div_lt_iff₀ hn).mp hd]
    exact E6.criticalMass hu hf hβ radius_ge radius_top zero_lt_one hm h hd' hC hi
      hF.abs (fun z => abs_nonneg _) (bound he.extension β)
  · exact E6.integrablePowerMass hu hf hβ radius_ge radius_top zero_lt_one hC hi
      (trace_power h hF (hp h)) (bound he.extension β)

#print axioms mass

end NonLocalLib.Application.E5Tensor
