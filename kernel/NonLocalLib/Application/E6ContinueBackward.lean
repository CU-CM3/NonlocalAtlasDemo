module

public import NonLocalLib.Application.E6ContinueShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A backward increment inequality with square-integrable error

The test depends on the terminal time, and the weak equation is used
only through its integrated spatial identity. Monotonicity absorbs the
test norm, leaving the mean squared time-translation error.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Entropy

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {a b t s h δ : ℝ}

omit [InnerProductSpace ℝ Y] in
theorem reflect {F : ℝ → Y} (hh : 0 < h) (hi : IntegrableOn F (Ioc (t-h) t) volume) :
    IntegrableOn (fun s => F (t-s)) (Ioc 0 h) volume := by
  have h' := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (sub_le_self _ hh.le)).mpr hi).comp_sub_left t
  rw [sub_self,sub_sub_cancel] at h'
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp h'.symm

theorem absorb (P V Q A : Y) (hδ : 0 < δ) (hq : δ*‖Q‖^2 ≤ ⟪P-V,Q⟫)
    {d : ℝ} (hd : -⟪V,Q⟫ ≤ d) :
    -⟪Q,A⟫ ≤ d+δ⁻¹*‖A-P‖^2 := by
  have h := sq_nonneg (‖P-A‖ - δ*‖Q‖)
  have hi : ⟪P-A,Q⟫ ≤ ‖P-A‖*‖Q‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  rw [norm_sub_rev A P,← div_eq_inv_mul,add_comm d,← sub_le_iff_le_add,le_div_iff₀ hδ,real_inner_comm A Q]
  rw [inner_sub_left] at hi hq
  linarith only [h,mul_nonneg (norm_nonneg (P-A)) (mul_nonneg hδ.le (norm_nonneg Q)),
    mul_le_mul_of_nonneg_right hi hδ.le,mul_le_mul_of_nonneg_right hq hδ.le,
    mul_le_mul_of_nonneg_right hd hδ.le]

theorem pay [CompleteSpace Y] (G : Lp Y 2 (volume : Measure ℝ)) (V Q : Y)
    (hh : 0 < h) (hδ : 0 < δ) (hq : δ*‖Q‖^2 ≤ ⟪G t-V,Q⟫)
    {d : ℝ} (hd : -⟪V,Q⟫ ≤ d) :
    -⟪∫ s in Ioc (t-h) t, G s,Q⟫ ≤ d*h + δ⁻¹*error G h t := by
  have hg : MemLp G 2 (volume.restrict (Ioc (t-h) t)) :=
    (Lp.memLp G).mono_measure Measure.restrict_le_self
  have hi := reflect hh (t := t) (hg.integrable (by norm_num))
  have hj := hg.sub (memLp_const (G t))
  have hk : IntegrableOn (fun s => ‖G (t-s)-G t‖^2) (Ioc 0 h) volume :=
    reflect hh (t := t) ((memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj)
  have he : (∫ s in Ioc (t-h) t, G s) = ∫ s in Ioc 0 h, G (t-s) := by
    rw [← intervalIntegral.integral_of_le (sub_le_self _ hh.le),
      ← intervalIntegral.integral_of_le hh.le,intervalIntegral.integral_comp_sub_left,sub_zero]
  rw [he,real_inner_comm,← integral_inner hi,← integral_neg]
  have h₁ : Integrable (fun _ : ℝ => d) (volume.restrict (Ioc (0:ℝ) h)) := integrable_const _
  have h₂ : Integrable (fun s => δ⁻¹*‖G (t-s)-G t‖^2) (volume.restrict (Ioc 0 h)) :=
    Integrable.const_mul hk _
  have h₃ : Integrable (fun s => -⟪Q,G (t-s)⟫) (volume.restrict (Ioc 0 h)) :=
    (Integrable.const_inner (𝕜 := ℝ) Q hi).neg
  have h₄ : Integrable (fun s => d+δ⁻¹*‖G (t-s)-G t‖^2) (volume.restrict (Ioc 0 h)) := h₁.add h₂
  apply le_trans (integral_mono h₃ h₄ ?_)
  · rw [integral_add h₁ h₂,integral_const_mul,← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm h]
    rfl
  intro s
  exact absorb _ _ _ _ hδ hq hd

end Entropy

namespace Entropy

open E6TimePairing Density Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c m r δ a b : ℝ}
    {u v y g f : Lp ℝ 1 μ} {P V Q H : Energy (jumps μ σ c)}

variable {h t : ℝ} {G : Lp (Energy (jumps μ σ c)) 2 (volume : Measure ℝ)}

theorem backward (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hδ : 0 < δ) (hr : 0 < r) (hs : E6Jump.Step μ (jumps μ σ c) m r v g V)
    (hh : 0 < h) (hu : Power (jumps μ σ c) m u (G t))
    (hweak : SmoothIdentity μ (jumps μ σ c) ((y : E → ℝ)-(u : E → ℝ))
      (∫ s in Ioc (t-h) t, G s)) :
    phi m δ v u - phi m δ v y ≤
      (dist u g - phi m δ v u)/r*h + δ⁻¹*error G h t := by
  obtain ⟨Q,hQ,hq⟩ := test_energy hδ hu hs.power
  have he := use_test hσ hc hm hweak hQ
  apply (support_integral hm hδ v u y).trans
  rw [← neg_sub,he]
  exact pay G V Q hh hδ hq (source hσ hc hm hδ hr hs hQ)

#print axioms backward

end Entropy

end NonLocalLib.Application.E6Continue
