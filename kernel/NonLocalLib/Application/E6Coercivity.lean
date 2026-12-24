module

public import NonLocalLib.Application.E12Energy
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A level-set proof of fractional coercivity

The argument applies to both a quadratic difference and a nonlinear
flux paired with a power test. At x choose a ball whose volume is
proportional to the whole q-moment divided by |u(x)|^q. On the set
where |u(y)| is small the energy controls the increment. On the
complement we spend at most half of the volume on the q-moment.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Coercivity
open Real MeasureTheory Filter Set Metric Module E12Energy
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} {F : E × E → ℝ}
    {p d σ A r : ℝ}

def unitVol (μ : Measure E) := μ.real (ball 0 1)
def powerMass (μ : Measure E) (p : ℝ) (u : E → ℝ) := ∫ x, |u x|^p ∂μ
def cost (F : E × E → ℝ) (μ : Measure E) := ∫ z, F z ∂μ.prod μ

omit [Nontrivial E] [BorelSpace E] in
theorem unit_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < unitVol μ := by
  exact ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

def factor (μ : Measure E) (p : ℝ) := 2 * 2^p / unitVol μ

omit [Nontrivial E] [BorelSpace E] in
theorem factor_pos (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ) :
    0 < factor μ p := div_pos (by positivity) (unit_pos μ)

def coeff (μ : Measure E) (p σ A : ℝ) :=
  2 * A * factor μ p ^ (σ / (finrank ℝ E:ℝ)) / unitVol μ

omit [Nontrivial E] [BorelSpace E] in
theorem coeff_pos (μ : Measure E) [μ.IsAddHaarMeasure] (p σ : ℝ) (hA : 0 < A) :
    0 < coeff μ p σ A :=
  div_pos (mul_pos (by positivity) (rpow_pos_of_pos (factor_pos _ _) _)) (unit_pos _)

structure Lower (u : E → ℝ) (F : E × E → ℝ) (d σ A : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ F z
  bound : ∀ x y, |u y| < |u x| / 2 →
    |u x|^d ≤ A * ‖x-y‖ ^ ((finrank ℝ E:ℝ) + σ) * F (x,y)


omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Lower.point (h : Lower u F d σ A) (hp : 0 < p) (hσ : 0 < σ) (hA : 0 < A)
    (hr : 0 < r) (x y : E) (hx : 0 < |u x|) :
    (closedBall x r).indicator (fun _ => |u x|^p) y ≤
      A * r ^ ((finrank ℝ E:ℝ) + σ) * |u x|^(p-d) * F (x,y) + 2^p * |u y|^p := by
  have hF := h.nonneg (x,y)
  have ha := rpow_nonneg (abs_nonneg (u y)) p
  by_cases hy : y ∈ closedBall x r
  · rw [indicator_of_mem hy]
    rcases lt_or_ge |u y| (|u x| / 2) with hs|hs
    · have hn : 0 ≤ (finrank ℝ E:ℝ) + σ := by positivity
      have he : ‖x-y‖ ≤ r := by simpa [mem_closedBall,dist_comm,dist_eq_norm] using hy
      have hb := (h.bound x y hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (norm_nonneg _) he hn) hA.le) hF)
      apply le_add_of_le_of_nonneg _ (by positivity)
      have hc := mul_le_mul_of_nonneg_right hb (rpow_nonneg hx.le (p-d))
      rw [← rpow_add hx,show d+(p-d)=p by ring] at hc
      exact hc.trans_eq (by ring)
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [← mul_rpow (by norm_num) (abs_nonneg _)]
      exact rpow_le_rpow hx.le (by linarith only [hs]) hp.le
  · rw [indicator_of_notMem hy]
    positivity

omit [Nontrivial E] in
theorem Lower.row (h : Lower u F d σ A) (hp : 0 < p) (hσ : 0 < σ) (hA : 0 < A)
    (hr : 0 < r) (x : E) (hx : 0 < |u x|) (hu : Integrable (fun y => |u y|^p) μ)
    (hf : Integrable (fun y => F (x,y)) μ) :
    unitVol μ * r^(finrank ℝ E:ℝ) * |u x|^p ≤
      A * r ^ ((finrank ℝ E:ℝ) + σ) * |u x|^(p-d) * (∫ y, F (x,y) ∂μ)
      + 2^p * powerMass μ p u := by
  let b := A * r ^ ((finrank ℝ E:ℝ) + σ) * |u x|^(p-d)
  have h1 : Integrable ((closedBall x r).indicator (fun _ => |u x|^p)) μ :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have h2 : Integrable (fun y => b * F (x,y) + 2^p * |u y|^p) μ :=
    (hf.const_mul b).add (hu.const_mul _)
  have hi := integral_mono h1 h2 (fun y => h.point hp hσ hA hr x y hx)
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
    Measure.addHaar_real_closedBall μ x hr.le,integral_add (hf.const_mul b) (hu.const_mul _),
    integral_const_mul,integral_const_mul] at hi
  rw [rpow_natCast,mul_comm (unitVol μ)]
  exact hi

theorem Lower.pointwise (h : Lower u F d σ A) (hp : 0 < p) (hσ : 0 < σ) (hA : 0 < A)
    (hd : p-d = p * (σ / (finrank ℝ E:ℝ)))
    (hu : Integrable (fun y => |u y|^p) μ) (hJ : 0 < powerMass μ p u)
    (x : E) (hf : Integrable (fun y => F (x,y)) μ) :
    |u x|^p ≤ coeff μ p σ A * powerMass μ p u ^ (σ / (finrank ℝ E:ℝ)) *
      ∫ y, F (x,y) ∂μ := by
  have hv := unit_pos μ
  have hc := coeff_pos μ p σ hA
  rcases (abs_nonneg (u x)).eq_or_lt with hx|hx
  · rw [← hx,zero_rpow hp.ne']
    exact mul_nonneg (by positivity) (integral_nonneg (fun y => h.nonneg (x,y)))
  let n := (finrank ℝ E:ℝ)
  let J := powerMass μ p u
  have hn : 0 < n := by unfold n; exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  let r := (factor μ p * J / |u x|^p) ^ n⁻¹
  have hk := factor_pos μ p
  have hJ' : 0 < J := hJ
  have hbase : 0 < factor μ p * J / |u x|^p := by positivity
  have hr : 0 < r := rpow_pos_of_pos hbase _
  have he : r^n * |u x|^p = factor μ p * J := by
    unfold r
    rw [← rpow_mul hbase.le, inv_mul_cancel₀ hn.ne',rpow_one,
      div_mul_cancel₀ _ (rpow_pos_of_pos hx _).ne']
  have hs : r^σ * |u x|^(p-d) = (factor μ p)^ (σ/n) * J^(σ/n) := by
    rw [← mul_rpow hk.le hJ'.le, ← he, mul_rpow (by positivity) (by positivity),
      ← rpow_mul hr.le, ← rpow_mul hx.le, mul_div_cancel₀ _ hn.ne',hd]
  let T := ∫ y, F (x,y) ∂μ
  have h0 : unitVol μ * r^n * |u x|^p = 2 * (2^p * J) := by
    rw [mul_assoc,he,factor]
    field_simp
  have h1 := h.row hp hσ hA hr x hx hu hf
  have h2 : unitVol μ * r^n * |u x|^p ≤
      2 * (A * r^(n+σ) * |u x|^(p-d) * T) := by
    change unitVol μ * r^n * |u x|^p ≤ A * r^(n+σ) * |u x|^(p-d) * T + 2^p * J at h1
    linarith only [h0,h1]
  rw [rpow_add hr] at h2
  apply (mul_le_mul_iff_right₀ (show 0 < unitVol μ * r^n by positivity)).mp
  refine h2.trans_eq ?_
  change _ = unitVol μ * r^n * (2 * A * factor μ p ^ (σ/n) / unitVol μ * J^(σ/n) * T)
  rw [show 2 * (A * (r ^ n * r ^ σ) * |u x| ^ (p - d) * T) =
      2 * A * r ^ n * (r ^ σ * |u x| ^ (p - d)) * T by ring,hs]
  field_simp

theorem Lower.coercive (h : Lower u F d σ A) (hp : 0 < p) (hσ : 0 < σ)
    (hn : σ < (finrank ℝ E:ℝ)) (hA : 0 < A)
    (hd : p-d = p * (σ / (finrank ℝ E:ℝ)))
    (hu : Integrable (fun y => |u y|^p) μ) (hf : Integrable F (μ.prod μ)) :
    powerMass μ p u ^ (1 - σ / (finrank ℝ E:ℝ)) ≤ coeff μ p σ A * cost F μ := by
  let q := σ / (finrank ℝ E:ℝ)
  have hj : 0 ≤ powerMass μ p u := integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _
  rcases hj.eq_or_lt with hJ|hJ
  · rw [← hJ,zero_rpow (sub_pos.mpr ((div_lt_one (hσ.trans hn)).mpr hn)).ne']
    exact mul_nonneg (coeff_pos μ p σ hA).le (integral_nonneg h.nonneg)
  have h0 : powerMass μ p u ≤
      coeff μ p σ A * powerMass μ p u ^ q * cost F μ := by
    rw [cost,integral_prod _ hf,← integral_const_mul]
    refine integral_mono_ae hu (hf.integral_prod_left.const_mul _) ?_
    filter_upwards [hf.prod_right_ae] with x hx
    exact h.pointwise hp hσ hA hd hu hJ x hx
  apply (mul_le_mul_iff_left₀ (rpow_pos_of_pos hJ q)).mp
  rw [← rpow_add hJ,sub_add_cancel,rpow_one]
  exact h0.trans_eq (by ring)

/-- A real-valued form of Fatou allowing the integral upper bounds
to converge along the approximation. -/
theorem bounded_limit {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {K : ℕ → ℝ} {L : ℝ}
    (hf : ∀ n, Integrable (f n) ν) (hn : ∀ n x, 0 ≤ f n x)
    (hk : ∀ n, (∫ x, f n x ∂ν) ≤ K n) (ht : Tendsto K atTop (𝓝 L))
    (hg : Measurable g) (hc : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable g ν ∧ (∫ x, g x ∂ν) ≤ L := by
  have h0 (x : X) : 0 ≤ g x := ge_of_tendsto (hc x) (Eventually.of_forall fun n => hn n x)
  have hL : 0 ≤ L := ge_of_tendsto ht (Eventually.of_forall fun n =>
    (integral_nonneg (hn n)).trans (hk n))
  have hh : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≤ ENNReal.ofReal L := by
    let H := fun n x => ENNReal.ofReal (f n x)
    calc
      _ = ∫⁻ x, liminf (fun n => H n x) atTop ∂ν :=
        lintegral_congr_ae (Eventually.of_forall fun x => (ENNReal.tendsto_ofReal (hc x)).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, H n x ∂ν) atTop :=
        lintegral_liminf_le' (fun n => (hf n).aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun n => ENNReal.ofReal (K n)) atTop := by
        refine liminf_le_liminf ?_
        refine Eventually.of_forall fun n => ?_
        dsimp only [H]
        rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (Eventually.of_forall (hn n))]
        exact ENNReal.ofReal_le_ofReal (hk n)
      _ = ENNReal.ofReal L := (ENNReal.tendsto_ofReal ht).liminf_eq
  have hi : Integrable g ν := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).mpr
      (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)] at hh
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hL).mp hh⟩

end NonLocalLib.Application.E6Coercivity
