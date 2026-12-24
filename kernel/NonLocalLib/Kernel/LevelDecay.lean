module

public import NonLocalLib.Kernel.Pucci
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Power decay and scaling of superlevel measures
-/

@[expose] public section
noncomputable section

open MeasureTheory Module Metric Set Filter Topology
open scoped Pointwise

namespace NonLocalLib.Kernel.Pucci

/-- Exponent interpolating a geometric loss q at levels M^j. -/
def exponent (M q : ℝ) := -Real.log q / Real.log M

theorem exponent_pos {M q : ℝ} (hM : 1 < M) (hq : q ∈ Ioo 0 1) :
    0 < exponent M q :=
  div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) (Real.log_pos hM)

theorem exponent_eq {M q : ℝ} (hM : 1 < M) (hq : q ∈ Ioo 0 1) :
    M ^ (-exponent M q) = q := by
  have hlog := Real.log_pos hM
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hM), exponent,
    show Real.log M * -(-Real.log q / Real.log M) = Real.log q by field_simp]
  exact Real.exp_log hq.1

/-- Interpolate a discrete distribution inequality for all positive levels. -/
theorem tail_of_geometric {F : ℝ → ℝ} {A M q : ℝ}
    (hF : Antitone F) (hA : 0 ≤ A) (hb : ∀ t, F t ≤ A)
    (hM : 1 < M) (hq : q ∈ Ioo 0 1) (hg : ∀ j : ℕ, F (M ^ j) ≤ A * q ^ j)
    {t : ℝ} (ht : 0 < t) :
    F t ≤ (A * M ^ (exponent M q)) * t ^ (-exponent M q) := by
  have h0 := zero_lt_one.trans hM
  have hp := exponent_pos hM hq
  have he : (A * M ^ (exponent M q)) * t ^ (-exponent M q) =
      A * (t/M) ^ (-exponent M q) := by
    rw [Real.div_rpow ht.le h0.le, Real.rpow_neg h0.le, div_inv_eq_mul]
    ring
  rw [he]
  rcases le_total 1 t with h | h
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near h hM
    have hle : t/M ≤ M^n := (div_le_iff₀ h0).mpr (by simpa [pow_succ] using hn'.le)
    refine (hF hn).trans ((hg n).trans (mul_le_mul_of_nonneg_left ?_ hA))
    have hpow : (M^n) ^ (-exponent M q) = q^n := by
      rw [← Real.rpow_natCast_mul h0.le, mul_comm (n:ℝ), Real.rpow_mul_natCast h0.le,
        exponent_eq hM hq]
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos (div_pos ht h0) hle (neg_nonpos.mpr hp.le)
  · have ht1 : t/M ≤ 1 := (div_le_one h0).mpr (h.trans hM.le)
    exact (hb t).trans (le_mul_of_one_le_right hA
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos ht h0) ht1 (neg_nonpos.mpr hp.le)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def level (u : E → ℝ) (r t : ℝ) : Set E := {x | x ∈ ball 0 r ∧ t < u x}

def tail (u : E → ℝ) (r t : ℝ) : ℝ := volume.real (level u r t)

theorem level_finite (u : E → ℝ) (r t : ℝ) : volume (level u r t) < ⊤ :=
  (measure_mono (show level u r t ⊆ ball 0 r from fun _ h => h.1)).trans_lt measure_ball_lt_top

theorem tail_antitone (u : E → ℝ) (r : ℝ) : Antitone (tail u r) := by
  intro t t' htt
  exact measureReal_mono (show level u r t' ⊆ level u r t from
    fun _ h => ⟨h.1, htt.trans_lt h.2⟩) (level_finite _ _ _).ne

theorem tail_le (u : E → ℝ) (r t : ℝ) : tail u r t ≤ volume.real (ball (0:E) r) :=
  measureReal_mono (show level u r t ⊆ ball 0 r from fun _ h => h.1) measure_ball_lt_top.ne

theorem tail_zoom {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (u : E → ℝ) (t : ℝ) :
    tail u r t = r ^ (finrank ℝ E) * tail (zoom r c u) 1 (c*t) := by
  have he : level u r t = r • level (zoom r c u) 1 (c*t) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp only [level, mem_ofPred_eq, mem_ball, dist_zero_right, zoom, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_lt_iff₀ hr, mul_one,
      smul_inv_smul₀ hr.ne', mul_lt_mul_iff_right₀ hc]
  rw [tail, tail, measureReal_def, measureReal_def, he, Measure.addHaar_smul_of_nonneg _ hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- Unit-radius estimate, including convergence of the extremal integral at every point. -/
def UnitTail (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a b σ θ C p : ℝ) : Prop :=
  ∀ v : E → ℝ, Super a b σ θ 1 v → v 0 ≤ 1 → ∀ t : ℝ, 0 < t → tail v 1 t ≤ C * t ^ (-p)

/-- Dilate the inequality, apply the unit estimate, and remove the regularizing
offset by a one-sided limit. This also handles vanishing data. -/
theorem UnitTail.scale {a b σ θ C p r C₀ : ℝ} {u : E → ℝ}
    (h : UnitTail E a b σ θ C p) (hp : 0 < p) (hθ : θ ∈ Ioc 0 1)
    (hr : 0 < r) (hc : 0 ≤ C₀) (hu : Super a b σ C₀ r u) (t : ℝ) (ht : 0 < t) :
    tail u r t ≤ (C * θ ^ (-p)) * r ^ finrank ℝ E *
      (u 0 + C₀ * r ^ σ) ^ p * t ^ (-p) := by
  let A := u 0 + C₀ * r ^ σ
  have hA : 0 ≤ A := add_nonneg (hu.1 0) (mul_nonneg hc (Real.rpow_nonneg hr.le σ))
  have hlim : Tendsto (fun τ : ℝ => (C * θ ^ (-p)) * r ^ finrank ℝ E *
      (A + τ) ^ p * t ^ (-p)) (𝓝[>] 0)
      (𝓝 ((C * θ ^ (-p)) * r ^ finrank ℝ E * A ^ p * t ^ (-p))) := by
    have hlin : Tendsto (fun τ : ℝ => A + τ) (𝓝[>] 0) (𝓝 A) := by
      simpa using (tendsto_const_nhds (x := A)).add
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    exact (tendsto_const_nhds.mul (hlin.rpow_const (Or.inr hp.le))).mul tendsto_const_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ0 : 0 < τ := hτ
  have hden := add_pos_of_nonneg_of_pos hA hτ0
  have hpos := div_pos hθ.1 hden
  have hsmall : r ^ σ * (θ / (A + τ)) * C₀ ≤ θ := by
    rw [show r ^ σ * (θ / (A + τ)) * C₀ = θ * (C₀ * r ^ σ / (A + τ)) by ring]
    apply mul_le_of_le_one_right hθ.1.le
    rw [div_le_one hden]
    unfold A
    linarith [hu.1 0]
  have hzero : zoom r (θ / (A + τ)) u 0 ≤ 1 := by
    rw [zoom, smul_zero, div_mul_eq_mul_div, div_le_one hden]
    exact (mul_le_of_le_one_left (hu.1 0) hθ.2).trans
      ((le_add_of_nonneg_right (mul_nonneg hc (Real.rpow_nonneg hr.le σ))).trans
        (le_add_of_nonneg_right hτ0.le))
  have hb := h _ (hu.zoom_unit hr hpos.le hsmall) hzero _ (mul_pos hpos ht)
  rw [tail_zoom hr hpos u t]
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hr.le _)).trans_eq ?_
  rw [Real.mul_rpow hpos.le ht.le, Real.div_rpow hθ.1.le hden.le, Real.rpow_neg hden.le]
  field_simp

end NonLocalLib.Kernel.Pucci
