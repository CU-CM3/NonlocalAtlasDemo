module

public import NonLocalLib.Application.N19Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Global regularity with the spectral energy for horizontal derivatives.
For the half-order case separate the spectral graph estimate from any
domain-specific equivalence with the classical H² norm. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

open NonLocalLib.Kernel.Extension

variable {s k β δ : ℝ} {e : ℕ → ℝ} {U : ℝ → H} {f : H}

private lemma summed {μ : Measure ℝ} {V : ℝ → H} (b : HilbertBasis ℕ ℝ H)
    (M : ℕ → ℝ → ℝ) (ok : ∀ n, Integrable (M n) μ)
    (dom : ∀ n, ∀ᵐ y ∂μ, ⟪b n,V y⟫^2 ≤ M n y)
    (meas : ∀ n, Measurable (fun y => ⟪b n,V y⟫^2))
    (norm : Measurable (fun y => ‖V y‖^2))
    {A : ℝ} (sum : HasSum (fun n => ∫ y, M n y ∂μ) A) :
    Integrable (fun y => ‖V y‖^2) μ ∧ (∫ y, ‖V y‖^2 ∂μ) ≤ A := by
  let T := fun n y => ⟪b n,V y⟫^2
  have pos (n : ℕ) (y : ℝ) : 0 ≤ T n y := sq_nonneg _
  have int (n : ℕ) : Integrable (T n) μ := by
    apply (ok n).mono' (meas n).aestronglyMeasurable
    filter_upwards [dom n] with y hy
    rw [Real.norm_of_nonneg (pos n y)]
    exact hy
  have maj (n : ℕ) : (∫ y, T n y ∂μ) ≤ ∫ y, M n y ∂μ :=
    integral_mono_ae (int n) (ok n) (dom n)
  have hp (n : ℕ) : 0 ≤ ∫ y, T n y ∂μ := integral_nonneg (fun y => pos n y)
  have sm : Summable (fun n => ∫ y, T n y ∂μ) := by
    refine Summable.of_norm_bounded sum.summable fun n => ?_
    rw [Real.norm_of_nonneg (hp n)]
    exact maj n
  have a : (∫⁻ y, ENNReal.ofReal (‖V y‖^2) ∂μ) =
      ENNReal.ofReal (∑' n, ∫ y, T n y ∂μ) := by
    have rhs (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (int n)
      (Eventually.of_forall (pos n))
    rw [ENNReal.ofReal_tsum_of_nonneg hp sm]
    simp_rw [rhs]
    rw [← lintegral_tsum (fun n => (meas n).ennreal_ofReal.aemeasurable)]
    apply lintegral_congr
    intro y
    change ENNReal.ofReal _ = ∑' n, ENNReal.ofReal (T n y)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => pos i y) (parseval b _).summable]
    exact congrArg _ (parseval b _).tsum_eq.symm
  have i : Integrable (fun y => ‖V y‖^2) μ := by
    refine ⟨norm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ => sq_nonneg _)).mpr ?_⟩
    rw [a]
    exact ENNReal.ofReal_lt_top
  have z := ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun _ => sq_nonneg _)
  rw [a] at z
  refine ⟨i,?_⟩
  apply le_trans _ (sm.tsum_le_tsum maj sum.summable |>.trans_eq sum.tsum_eq)
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp)).mp z.le

-- claim: N19-t2-7@2
/-- Theorem 2.7 with a spectral second-order bound at half order.
The first component is the square of the horizontal Laplacian plus
the mixed energy. The pure vertical derivative is taken in L²(Ω). -/
theorem regularity [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [CompleteSpace H] (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) (hf : NonLocalLib.Kernel.Extension.Finite (1-s) e (coord b f))
    (hk : 0 < k) (gap : ∀ n, k^2 ≤ e n)
    (hd : 0 < δ) (param : δ = β - 2 * (1 - 2 * s) - 1) :
    (∀ n, IntegrableOn (mixed b e s U n) (Ioi 0)) ∧
    HasSum (fun n => ∫ y in Ioi 0, mixed b e s U n y) (constant s * sobolev b e (1-s) f) ∧
    (IntegrableOn (fun y => y^β * ‖deriv (deriv U) y‖^2) (Ioi 0) ∧
      (∫ y in Ioi 0, y^β * ‖deriv (deriv U) y‖^2) ≤
        highConstant s ^ 2 * moment δ k * ‖f‖^2) ∧
    (s = 1/2 → IntegrableOn (fun y => ‖deriv (deriv U) y‖^2) (Ioi 0) ∧
      (∫ y in Ioi 0, ‖deriv (deriv U) y‖^2) ≤ constant s * sobolev b e (1-s) f) := by
  have ok := fun n => (integralMode hs he hu n).1
  have h := mixed_total hs he hu hf
  refine ⟨ok,h,verticalGlobal hs he hu hk gap hd param,fun half => ?_⟩
  have d := measurable_deriv (deriv U)
  exact summed b _ ok (half_mode hs he hu half) (fun n => by fun_prop) (by fun_prop) h

#print axioms regularity
end NonLocalLib.Application.N19.Spectral
