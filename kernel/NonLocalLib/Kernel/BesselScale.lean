module

public import NonLocalLib.Kernel.SobolevDual
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bessel spaces with a frequency scale

The factor κ allows both cycles and angular frequencies in exactly the
same Fourier convention. Charts are onto L². The duality formula is
complex linear in the test when the test is unconjugated.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ComplexConjugate

namespace NonLocalLib.Kernel.BesselScale

open RadialDerivative L2Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def factor (κ t : ℝ) (ξ : E) : ℂ := (((1 + ‖κ • ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)

theorem factor_growth (κ t : ℝ) :
    (factor (E := E) κ t).HasTemperateGrowth := by
  have h : (fun ξ : E => κ • ξ).HasTemperateGrowth := by fun_prop
  exact Complex.ofRealCLM.hasTemperateGrowth.comp
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E (t / 2)).comp h)

theorem factor_add (κ s t : ℝ) (ξ : E) :
    factor κ (s + t) ξ = factor κ s ξ * factor κ t ξ := by
  rw [factor, factor, factor, add_div, Real.rpow_add (by positivity), Complex.ofReal_mul]

theorem factor_cancel (κ t : ℝ) (ξ : E) : factor κ t ξ * factor κ (-t) ξ = 1 := by
  rw [← factor_add, add_neg_cancel]
  simp [factor]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def tests (κ t : ℝ) : 𝓢(E, ℂ) →L[ℂ] Data E :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume) ∘L SchwartzMap.smulLeftCLM ℂ (factor κ t) ∘L
    fourierCLM ℂ 𝓢(E, ℂ)

def decode (κ t : ℝ) (w : Data E) : 𝓢'(E, ℂ) :=
  𝓕⁻ (smulLeftCLM ℂ (factor κ (-t)) (w : 𝓢'(E, ℂ)))

theorem tests_ae (κ t : ℝ) (φ : 𝓢(E, ℂ)) :
    ⇑(tests κ t φ) =ᵐ[volume] fun ξ => factor κ t ξ * 𝓕 φ ξ := by
  refine ((SchwartzMap.smulLeftCLM ℂ (factor κ t) (𝓕 φ)).coeFn_toLp
    (p := 2) two_ne_zero volume).trans ?_
  filter_upwards with ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (factor_growth _ _), smul_eq_mul]

theorem tests_dense (κ t : ℝ) : DenseRange (tests (E := E) κ t) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  intro u
  refine closure_mono ?_ (hd u)
  rintro _ ⟨ψ, rfl⟩
  let φ := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (factor κ (-t)) ψ)
  refine ⟨φ, Lp.ext ((tests_ae κ t φ).trans ?_)⟩
  filter_upwards [ψ.coeFn_toLp (p := 2) two_ne_zero volume] with ξ hx
  change factor κ t ξ * 𝓕 φ ξ = (ψ.toLp 2 volume) ξ
  rw [hx, show 𝓕 φ = _ from fourier_fourierInv_eq _,
    SchwartzMap.smulLeftCLM_apply_apply (factor_growth _ _), smul_eq_mul, ← mul_assoc,
    factor_cancel, one_mul]

theorem compact_dense (κ t : ℝ) :
    Dense (tests (E := E) κ t '' {φ | HasCompactSupport (φ : E → ℂ)}) :=
  (tests_dense κ t).dense_image (tests κ t).continuous SchwartzMap.dense_hasCompactSupport

theorem pair (κ t : ℝ) (w : Data E) (φ : 𝓢(E, ℂ)) :
    decode κ (-t) w (conjugateTest φ) = inner ℂ (tests κ t φ) w := by
  rw [decode, neg_neg, TemperedDistribution.fourierInv_apply, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tests_ae κ t φ] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (factor_growth _ _), inverse_conjugate,
    RCLike.inner_apply]
  simp only [factor, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

/-- Riesz representation determines both the field and the dual norm. -/
theorem represent (κ t : ℝ) (L : StrongDual ℂ (Data E)) :
    ∃! w : Data E, ‖w‖ = ‖L‖ ∧
      ∀ φ : 𝓢(E, ℂ), decode κ (-t) w (conjugateTest φ) = conj (L (tests κ t φ)) := by
  let R := InnerProductSpace.toDual ℂ (Data E)
  refine ⟨R.symm L, ⟨R.symm.norm_map L, ?_⟩, ?_⟩
  · intro φ
    rw [pair, ← inner_conj_symm]
    exact congrArg (conj : ℂ → ℂ) InnerProductSpace.toDual_symm_apply
  · rintro w ⟨_, hw⟩
    apply R.injective
    rw [R.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro v
    refine (tests_dense κ t).induction_on (p := fun z => R w z = L z) v
      (isClosed_eq (R w).continuous L.continuous) ?_
    intro φ
    have h := congrArg (conj : ℂ → ℂ) (hw φ)
    rw [pair, inner_conj_symm, starRingEnd_self_apply] at h
    exact h

theorem decode_tests (κ t : ℝ) (φ : 𝓢(E, ℂ)) :
    decode κ t (tests κ t φ) = (φ : 𝓢'(E, ℂ)) := by
  have h : smulLeftCLM ℂ (factor κ (-t)) (tests κ t φ : 𝓢'(E, ℂ)) =
      ((𝓕 φ).toLp 2 volume : 𝓢'(E, ℂ)) := by
    ext ψ
    rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [tests_ae κ t φ, (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume]
      with ξ hξ hg
    rw [hξ, hg, SchwartzMap.smulLeftCLM_apply_apply (factor_growth _ _)]
    simp only [smul_eq_mul]
    rw [mul_comm (factor κ (-t) ξ), mul_assoc, ← mul_assoc (factor κ (-t) ξ),
      mul_comm (factor κ (-t) ξ), factor_cancel, one_mul]
  rw [decode, h, Lp.toTemperedDistribution_toLp_eq,
    ← fourier_toTemperedDistributionCLM_eq, fourierInv_fourier_eq]

omit [FiniteDimensional ℝ E] in
theorem lowering_bound (κ : ℝ) {s t : ℝ} (ht : t ≤ s) :
    Bound 1 (factor (E := E) κ (t - s)) := by
  refine ⟨zero_le_one, (factor_growth _ _).1.continuous.measurable, fun ξ => ?_⟩
  rw [factor, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by norm_num))

/-- Lowering the order is a contraction and leaves the distribution unchanged. -/
theorem lower (κ : ℝ) {s t : ℝ} (ht : t ≤ s) :
    ∃ L : Data E →L[ℂ] Data E, ‖L‖ ≤ 1 ∧ ∀ w, decode κ t (L w) = decode κ s w := by
  have hb := lowering_bound (E := E) κ ht
  refine ⟨op volume 1 (factor κ (t - s)), hb.op_norm volume, fun w => ?_⟩
  ext φ
  simp only [decode, TemperedDistribution.fourierInv_apply, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hb.apply_ae w] with ξ hx
  rw [hx, SchwartzMap.smulLeftCLM_apply_apply (factor_growth _ _),
    SchwartzMap.smulLeftCLM_apply_apply (factor_growth _ _)]
  simp only [smul_eq_mul]
  have he : factor κ (-t) ξ * factor κ (t - s) ξ = factor κ (-s) ξ := by
    rw [← factor_add, show -t + (t - s) = -s by ring]
  rw [← he]
  ring

end NonLocalLib.Kernel.BesselScale
