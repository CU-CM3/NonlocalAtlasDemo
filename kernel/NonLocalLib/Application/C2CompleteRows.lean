module

public import NonLocalLib.Application.C2CompleteProfile
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · Physical rows at arbitrary radii

Compare the Fourier symbol with the translated L² differences
of an H¹ function in (5.10), PDF pp. 26–28. Reflection removes
the real even component before integrating. The second moment
alone suffices throughout the centered calculation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real Metric
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open NonLocalLib.Kernel.Fractional (phase)
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {n : ℕ} {k : ℝ → ℝ}

def frequencyRow (k : ℝ → ℝ) (i : Fin n) (ξ z : R n) :=
  oddWeight k (frame n i) z * stepSymbol z ξ

theorem frequency_integrable (H : SecondMoment n k) (i : Fin n) (ξ : R n) :
    Integrable (frequencyRow k i ξ) := by
  have hm := odd_measurable H i
  have hs : Measurable (fun z => stepSymbol z ξ) := by unfold stepSymbol phase; fun_prop
  apply (H.finite.mul_const (2*π)).mono' (hm.mul hs).aestronglyMeasurable
  filter_upwards with z
  change ‖frequencyRow k i ξ z‖ ≤ _
  rw [frequencyRow, norm_mul]
  refine (mul_le_mul (odd_bound H i z) (stepSymbol_small z ξ) (norm_nonneg _)
    ((norm_nonneg _).trans (odd_bound H i z))).trans_eq ?_
  ring

theorem frequency_reflect (k : ℝ → ℝ) (i : Fin n) (ξ z : R n) :
    frequencyRow k i ξ z + frequencyRow k i ξ (-z) =
      (k ‖z‖ * (⟪frame n i,z⟫ * Real.sin ⟪(2*π) • ξ,z⟫)) •
        (2 * Complex.I / (weight ξ : ℂ)) := by
  simp only [frequencyRow, oddWeight, stepSymbol, phase, norm_neg, inner_neg_right,
    neg_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.real_smul,
    Complex.ofReal_sin, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

theorem frequency_integral (H : SecondMoment n k) (i : Fin n) (ξ : R n) :
    (∫ z, frequencyRow k i ξ z) = multiplier 1 (cycles k (frame n i)) ξ := by
  have h := frequency_integrable H i ξ
  have hn : Integrable (fun z => frequencyRow k i ξ (-z)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable h
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  have e : (∫ z, frequencyRow k i ξ z + frequencyRow k i ξ (-z)) =
      (2:ℂ) * ∫ z, frequencyRow k i ξ z := by
    rw [integral_add h hn, integral_neg_eq_self _ volume, two_mul]
  rw [← e]
  simp_rw [frequency_reflect]
  rw [integral_smul_const, Complex.real_smul, multiplier, Real.rpow_one, cycles,
    amplitude, Complex.ofReal_div]
  ring

theorem transformed (k : ℝ → ℝ) (i : Fin n) (u : Data (R n)) (z : R n) :
    ⇑(𝓕 (row k (frame n i) u z) : Data (R n)) =ᵐ[volume]
      fun ξ => frequencyRow k i ξ z * u ξ := by
  rw [row, fourier_smul, step, ContinuousLinearMap.comp_apply,
    fourierInvCLM_apply, fourier_fourierInv_eq]
  filter_upwards [Lp.coeFn_smul (oddWeight k (frame n i) z)
    (L2Multiplier.op volume 2 (stepSymbol z) u), (stepSymbol_bound z).apply_ae u]
    with ξ hξ hξ'
  rw [hξ, Pi.smul_apply, hξ', smul_eq_mul, frequencyRow, mul_assoc]

/-- The Fourier transform commutes with integration of the
L²-valued rows. Evaluation of the multiplier uses only the
second moment and the translation identity. -/
theorem integral_eq (H : SecondMoment n k) (i : Fin n) (u : Data (R n)) :
    (∫ z, row k (frame n i) u z) = 𝓕⁻ (orderMap k (frame n i) 1 u) := by
  have hi := physical_integrable H i u
  let g := fun z ξ => frequencyRow k i ξ z * u ξ
  have hm : StronglyMeasurable (uncurry g) := by
    have ho := odd_measurable H i
    have hu := (Lp.stronglyMeasurable u).measurable
    apply Measurable.stronglyMeasurable
    unfold uncurry g frequencyRow stepSymbol phase weight
    fun_prop
  have hF := (fourierCLM ℂ (Data (R n))).integrable_comp hi
  have he := L2Multiplier.rows_ae hF hm (transformed k i u)
  have b := order_multiplier H.measurable H.nonneg ((frame n).orthonormal.1 i)
    zero_le_one le_rfl H.order_one
  apply (fourierEquiv ℂ (Data (R n))).injective
  change 𝓕 (_ : Data (R n)) = 𝓕 (𝓕⁻ _ : Data (R n))
  rw [fourier_fourierInv_eq]
  change fourierCLM ℂ (Data (R n)) _ = _
  rw [← (fourierCLM ℂ (Data (R n))).integral_comp_comm hi]
  apply Lp.ext
  unfold orderMap cost
  refine he.trans ?_
  filter_upwards [b.apply_ae u] with ξ hξ
  unfold g
  rw [integral_mul_const, frequency_integral H, hξ]

/-- Joint measurability of the centered integrand. -/
theorem measurable_edge (H : SecondMoment n k) (i : Fin n) (u : Data (R n)) :
    StronglyMeasurable (uncurry (edge k (frame n i) (physical u))) := by
  have hm := H.measurable
  have hu := (Lp.stronglyMeasurable (physical u)).measurable
  apply Measurable.stronglyMeasurable
  unfold uncurry edge oddWeight Increment.diff
  fun_prop

theorem rows_integrable (H : SecondMoment n k) (i : Fin n) (u : Data (R n)) :
    ∀ᵐ x, Integrable (fun z => edge k (frame n i) (physical u) z x) := by
  let F := edge k (frame n i) (physical u)
  have h (j : ℕ) : ∀ᵐ x, x ∈ closedBall (0 : R n) j → Integrable (fun z => F z x) := by
    let S := closedBall (0 : R n) j
    have hS := isCompact_closedBall (0 : R n) j
    let v : Data (R n) :=
      indicatorConstLp 2 hS.measurableSet (hS.measure_lt_top (μ := volume)).ne (1 : ℂ)
    have hi := L2Multiplier.tested_integrable (physical_integrable H i u)
      (measurable_edge H i u) (row_repr k (frame n i) u (fun z => step_ae z u)) v
    filter_upwards [hi.prod_left_ae, (show ⇑v =ᵐ[volume] S.indicator (fun _ => (1 : ℂ)) from
      indicatorConstLp_coeFn)] with x hx hv
    intro hm
    have hvx : v x = 1 := hv.trans (Set.indicator_of_mem hm _)
    simpa only [F, uncurry_apply_pair, hvx, one_mul] using hx
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨j,hj⟩ := exists_nat_gt ‖x‖
  exact hx j (by rw [mem_closedBall, dist_zero_right]; exact hj.le)

theorem centered_rows (H : SecondMoment n k) (i : Fin n)
    (u : NonLocalLib.Application.C2Complete.Sobolev.H n 1) :
    ∀ᵐ x, Integrable (fun z => edge k (frame n i) (physicalInput n u) z x) ∧
      (∫ z, edge k (frame n i) (physicalInput n u) z x) = forward k i u x := by
  let a := coord n 1 u
  have he := L2Multiplier.rows_ae (physical_integrable H i a) (measurable_edge H i a)
    (row_repr k (frame n i) a (fun z => step_ae z a))
  rw [integral_eq H] at he
  filter_upwards [he, rows_integrable H i a] with x hx hi
  exact ⟨hi,hx.symm⟩

#print axioms centered_rows

end NonLocalLib.Application.C2Complete.Sobolev
