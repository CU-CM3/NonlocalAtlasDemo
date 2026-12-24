module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time increments for homogeneous contractions

A time rescaling compares solutions at different times using only a
same-time contraction. Fatou's lemma then transfers the bound to the
pointwise derivative of a chosen representative when it exists.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeScaling
open Filter Topology Real MeasureTheory Set
open scoped ENNReal

def factor (m t h : ℝ) := (1 + h/t)^((1-m)⁻¹)

def budget (m t h M : ℝ) := 2 * |h⁻¹ * (factor m t h - 1)| * M

theorem limit {m t : ℝ} (hm : m ≠ 1) (ht : 0 < t) (M : ℝ) :
    Tendsto (fun h => budget m t h M) (𝓝[≠] 0) (𝓝 (2*M / (|m-1| * t))) := by
  have d : HasDerivAt (factor m t) (1/t * (1-m)⁻¹) 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).div_const t).const_add 1).rpow_const
      (p := (1-m)⁻¹) (Or.inl (by simp))
    unfold factor
    simpa using h
  have c : factor m t 0 = 1 := by simp [factor]
  have a := ((d.tendsto_slope_zero.abs).const_mul 2).mul_const M
  have eq : 2 * |1/t * (1-m)⁻¹| * M = 2*M / (|m-1| * t) := by
    rw [abs_mul,abs_div,abs_one,abs_of_pos ht,abs_inv,abs_sub_comm]
    have hm1 := sub_ne_zero.mpr hm
    field_simp
  simpa only [eq, zero_add, smul_eq_mul,c,budget] using a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scaling identity is only needed on the ray through the given datum. -/
structure Law (S : ℝ → E → E) (f : E) (m : ℝ) : Prop where
  zero : ∀ s > 0, S s 0 = 0
  contract : ∀ s > 0, ∀ u v, ‖S s u - S s v‖ ≤ ‖u-v‖
  scale : ∀ t > 0, ∀ h : ℝ, 0 < t+h →
    S (t+h) (factor m t h • f) = factor m t h • S t f

variable {S : ℝ → E → E} {f : E} {m t : ℝ}

theorem Law.increment (H : Law S f m) (ht : 0 < t) {h : ℝ} (hh : 0 < t+h) :
    ‖h⁻¹ • (S (t+h) f - S t f)‖ ≤ budget m t h ‖f‖ := by
  let a := factor m t h
  have norm : ‖S t f‖ ≤ ‖f‖ := by
    simpa [H.zero _ ht] using H.contract t ht f 0
  have sm (v : E) : a • v - v = (a-1) • v := by rw [sub_smul,one_smul]
  have first := H.contract (t+h) hh f (a • f)
  rw [show S (t+h) (a • f) = a • S t f from H.scale t ht h hh,
    norm_sub_rev f, sm, norm_smul,Real.norm_eq_abs] at first
  have last : ‖a • S t f - S t f‖ ≤ |a-1| * ‖f‖ := by
    rw [sm, norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left norm (abs_nonneg _)
  have row : ‖S (t+h) f - S t f‖ ≤ |a-1| * ‖f‖ + |a-1| * ‖f‖ := by
    calc
      _ = ‖S (t+h) f - a • S t f + (a • S t f - S t f)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add first last)
  rw [norm_smul,Real.norm_eq_abs,budget,abs_mul]
  apply (mul_le_mul_of_nonneg_left row (abs_nonneg _)).trans_eq
  unfold a
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The approximating functions need not be uniformly dominated.
A bound converging to a finite constant is enough. -/
theorem fatou {F : ℝ → X → ℝ} {g : X → ℝ} {b : ℝ → ℝ} {B : ℝ}
    (hf : ∀ h, Integrable (F h) μ)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun h => F h x) (𝓝[≠] 0) (𝓝 (g x)))
    (hb : ∀ᶠ h in 𝓝[≠] (0:ℝ), (∫ x, ‖F h x‖ ∂μ) ≤ b h)
    (tb : Tendsto b (𝓝[≠] 0) (𝓝 B)) (pos : 0 ≤ B) :
    Integrable g μ ∧ (∫ x, |g x| ∂μ) ≤ B := by
  have mg := aemeasurable_of_tendsto_metrizable_ae (𝓝[≠] (0:ℝ))
    (fun h => (hf h).aemeasurable) hg
  have est : (∫⁻ x, ‖g x‖ₑ ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun h => ‖F h x‖ₑ) (𝓝[≠] (0:ℝ)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hg] with x hx
        exact hx.eNorm.liminf_eq.symm
      _ ≤ liminf (fun h => ∫⁻ x, ‖F h x‖ₑ ∂μ) (𝓝[≠] (0:ℝ)) :=
        lintegral_liminf_le' (f := fun h x => ‖F h x‖ₑ) (fun h => (hf h).aemeasurable.eNorm)
      _ ≤ liminf (fun h => ENNReal.ofReal (b h)) (𝓝[≠] (0:ℝ)) := by
        refine liminf_le_liminf ?_
        filter_upwards [hb] with h hh
        have hm := ENNReal.ofReal_le_ofReal hh
        rw [integral_norm_eq_lintegral_eNorm (hf h).aestronglyMeasurable,
          ENNReal.ofReal_toReal (hf h).hasFiniteIntegral.ne] at hm
        exact hm
      _ = _ := (ENNReal.tendsto_ofReal tb).liminf_eq
  refine ⟨⟨mg.aestronglyMeasurable,est.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  have v := ENNReal.toReal_mono ENNReal.ofReal_ne_top est
  rw [ENNReal.toReal_ofReal pos, ← integral_norm_eq_lintegral_eNorm mg.aestronglyMeasurable] at v
  exact v

theorem derivative {R : ℝ → Lp ℝ 1 μ → Lp ℝ 1 μ} {u : ℝ → X → ℝ} {g : X → ℝ}
    {p : Lp ℝ 1 μ} (H : Law R p m) (hm : m ≠ 1) (ht : 0 < t)
    (rep : ∀ s, u s =ᵐ[μ] R s p)
    (diff : ∀ᵐ x ∂μ, HasDerivAt (fun s => u s x) (g x) t) :
    Integrable g μ ∧ (∫ x, |g x| ∂μ) ≤ 2*‖p‖ / (|m-1| * t) := by
  let Q (h : ℝ) := h⁻¹ • (R (t+h) p - R t p)
  let A (h : ℝ) (x : X) := h⁻¹ * (u (t+h) x-u t x)
  have eq (h : ℝ) : A h =ᵐ[μ] Q h := by
    filter_upwards [Lp.coeFn_smul h⁻¹ (R (t+h) p - R t p),
      Lp.coeFn_sub (R (t+h) p) (R t p),rep (t+h),rep t] with x hx hs ha hb
    unfold A Q
    rw [hx,Pi.smul_apply,hs,Pi.sub_apply,ha,hb,smul_eq_mul]
  apply fatou (F := A) (b := fun h => budget m t h ‖p‖)
    (fun h => (L1.integrable_coeFn (Q h)).congr (eq h).symm) _ _ (limit hm ht _) (by positivity)
  · filter_upwards [diff] with x hx
    exact hx.tendsto_slope_zero
  · have around : ∀ᶠ h in 𝓝[≠] (0:ℝ), 0 < t+h := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show -t < 0 by linarith))]
        with h hh
      change -t < h at hh
      linarith
    filter_upwards [around] with h hh
    apply le_trans _ (H.increment ht hh)
    rw [L1.norm_eq_integral_norm]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [eq h] with x hx
    exact congrArg (fun r : ℝ => ‖r‖) hx

end NonLocalLib.Kernel.TimeScaling
