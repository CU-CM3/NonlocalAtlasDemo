module

public import NonLocalLib.Application.N4MeshApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common admissibility and error argument for both interpolants
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]


omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Approx.base (hv : Approx μ L B h f v)
    (ho : IsOpen Ω) (hΩ : μ Ω ≠ ⊤) (hf : Test Ω f) (hi : cthickening h (tsupport f) ⊆ Ω) :
    MemLp (f-v) 2 μ ∧ (∫ x, ((f-v) x)^2 ∂μ) ≤ (μ.real Ω*L^2)*h^2 := by
  have hm : Measurable (f-v) := hf.smooth.continuous.measurable.sub hv.meas
  let F := Ω.indicator fun _ => (L*h)^2
  have hF : Integrable F μ :=
    (integrableOn_const hΩ).integrable_indicator ho.measurableSet
  have hle : ∀ᵐ x ∂μ, ((f-v) x)^2 ≤ F x := by
    filter_upwards [hv.err] with x hx
    by_cases h : x ∈ Ω
    · unfold F
      rw [indicator_of_mem h,Pi.sub_apply,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    simp [F,h,hf.out h,hv.out hi h]
  have ht : Integrable (fun x => ((f-v) x)^2) μ :=
    hF.mono' (hm.pow_const _).aestronglyMeasurable (hle.mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)];exact hx)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ht,
    (integral_mono_ae ht hF hle).trans_eq ?_⟩
  unfold F
  rw [integral_indicator_const _ ho.measurableSet,smul_eq_mul]
  ring

theorem Approx.admit (hv : Approx μ L B h f v)
    (ho : IsOpen Ω) (hΩ : μ Ω ≠ ⊤) (hf : Test Ω f) (hsf : Sob μ s f)
    (hi : cthickening h (tsupport f) ⊆ Ω)
    (hh : h ∈ Icc (0:ℝ) 1) (hs : 0 < s) (hp : 2*s < p)
    (near : ∀ z : E, ‖z‖ ≤ 1 → shift μ (f-v) z ≤ C*‖z‖^p) :
    Solution μ s Ω v ∧ size μ s (f-v) ≤
      bound μ s p (μ.real Ω*L^2) (4*(μ.real Ω*L^2)+|C|) h := by
  obtain ⟨hm,he⟩ := hv.base ho hΩ hf hi
  have hc : Control μ p (μ.real Ω*L^2) C h (f-v) :=
    ⟨hsf.meas.sub hv.meas,hm,he,near⟩
  obtain ⟨hsob,hb⟩ := hc.result (mul_nonneg measureReal_nonneg (sq_nonneg _)) hh hs hp
  have ht := hsf.sub hsob
  rw [sub_sub_cancel] at ht
  have hk : IsCompact (cthickening h (tsupport f)) := IsCompact.cthickening hf.compact
  exact ⟨ht.interior ho (hk.of_isClosed_subset (isClosed_tsupport _) hv.support)
    (hv.support.trans hi) hv.bdd,hb⟩

end NonLocalLib.Application.N4.Conforming
