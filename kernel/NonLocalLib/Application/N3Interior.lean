module

public import NonLocalLib.Kernel.Moments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Interior constant-kernel demo

Real-arithmetic model of the midpoint pairs in `web/experiment.js`. N3 (24)
and (27) motivate this particular test. The moment correction is specific to
the demo. All pairs are evaluated on a full interval in ℝ. This file makes
no statement about the Neumann boundary problem or the paper's scheme (36).
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N3Interior

open NonLocalLib.Kernel NonLocalLib.Kernel.Moments
open Filter Real
open scoped Topology

/-- Constant density on the full interaction interval. -/
def density (δ : ℝ) : ℝ := 3 / (2 * δ ^ 3)

/-- Positive-side midpoint with step `δ / m` and index `0 ≤ j < m`. -/
def offset (δ : ℝ) (m j : ℕ) : ℝ := (j + (1 : ℝ) / 2) * (δ / m)

/-- The factor two is the prefactor of the nonlocal operator. Each term
already evaluates the left and right displacements as a single pair. -/
def weight (δ : ℝ) (m : ℕ) (_j : ℕ) : ℝ := 2 * density δ * (δ / m)

def raw (δ : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  stencil (Finset.range m) (weight δ m) (offset δ m) f x

def corrected (δ : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  normalized (Finset.range m) (weight δ m) (offset δ m) f x

def signal (y : ℝ) : ℝ := sin (π * y)

variable {δ : ℝ} {m : ℕ}

/-- The continuum normalization underlying the midpoint test. -/
theorem continuousMoment (hδ : 0 < δ) :
    (∫ z in -δ..δ, density δ * z ^ 2) = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_pow, density]
  norm_num
  field_simp
  ring

lemma midpointSquares (m : ℕ) :
    ∑ j ∈ Finset.range m, (j + (1 : ℝ) / 2) ^ 2 = (m : ℝ) ^ 3 / 3 - (m : ℝ) / 12 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma midpointFourths (m : ℕ) :
    ∑ j ∈ Finset.range m, (j + (1 : ℝ) / 2) ^ 4 =
      (m : ℝ) ^ 5 / 5 - (m : ℝ) ^ 3 / 6 + 7 * m / 240 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma midpointMoment (δ : ℝ) (m n : ℕ) :
    moment n (Finset.range m) (weight δ m) (offset δ m) =
      (2 * density δ * (δ / m) * (δ / m) ^ n) *
        ∑ j ∈ Finset.range m, (j + (1 : ℝ) / 2) ^ n := by
  rw [moment, Quadrature.eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [weight, offset, mul_pow]
  ring

lemma weightsPositive (hδ : 0 < δ) (hm : 0 < m) (j : ℕ) : 0 < weight δ m j := by
  unfold weight density
  positivity

lemma support (hδ : 0 < δ) (hm : 0 < m) (j : ℕ) (hj : j ∈ Finset.range m) :
    |offset δ m j| ≤ δ := by
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold offset
  rw [abs_of_pos (by positivity), ← mul_div_assoc, div_le_iff₀ hm', mul_comm δ]
  exact mul_le_mul_of_nonneg_right (by linarith) hδ.le

lemma momentPositive (hδ : 0 < δ) (hm : 0 < m) :
    0 < moment 2 (Finset.range m) (weight δ m) (offset δ m) := by
  refine second_pos _ _ _ (fun j _ => (weightsPositive hδ hm j).le)
    ⟨0, Finset.mem_range.mpr hm, weightsPositive hδ hm 0, ?_⟩
  unfold offset
  positivity

/-- For a fixed number of pairs the missing moment is independent of the
horizon. In particular the eight-pair deficit equals `1/256`. -/
theorem secondMoment (hδ : 0 < δ) (hm : 0 < m) :
    moment 2 (Finset.range m) (weight δ m) (offset δ m) =
      1 - 1 / (4 * (m : ℝ) ^ 2) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [midpointMoment, midpointSquares, density]
  field_simp
  ring

theorem fourthRatio (hδ : 0 < δ) (hm : 0 < m) :
    moment 4 (Finset.range m) (weight δ m) (offset δ m) /
      moment 2 (Finset.range m) (weight δ m) (offset δ m) =
      (3 / 5 - 7 / (20 * (m : ℝ) ^ 2)) * δ ^ 2 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [div_eq_iff (momentPositive hδ hm).ne', secondMoment hδ hm, midpointMoment,
    midpointFourths, density]
  field_simp
  ring

theorem raw_eq (hδ : 0 < δ) (hm : 0 < m) (f : ℝ → ℝ) (x : ℝ) :
    raw δ m f x = (1 - 1 / (4 * (m : ℝ) ^ 2)) * corrected δ m f x := by
  rw [raw, corrected, normalized, ← secondMoment hδ hm,
    mul_div_cancel₀ _ (momentPositive hδ hm).ne']

theorem correctedQuadratic (hδ : 0 < δ) (hm : 0 < m) (a b c x : ℝ) :
    corrected δ m (fun y => a * y ^ 2 + b * y + c) x = -(2 * a) := by
  simpa [corrected] using normalized_cubic (Finset.range m) (weight δ m) (offset δ m)
    x 0 a b c (momentPositive hδ hm).ne'

lemma signalPair (z : ℝ) :
    pair signal (1/2) z = 2 - 2 * cos (π * z) := by
  simp only [pair, signal, mul_add, mul_sub, show π * (1/2) = π / 2 by ring,
    sin_add, sin_sub, sin_pi_div_two, cos_pi_div_two]
  ring

lemma signalError (z : ℝ) :
    |pair signal (1/2) z - π ^ 2 * z ^ 2| ≤ π ^ 4 / 12 * z ^ 4 := by
  rw [signalPair]
  apply abs_le.mpr
  constructor
  · linarith only [cos_le_one_sub_sq_div_two_add_pow_four (π * z)]
  · linarith only [one_sub_sq_div_two_le_cos (x := π * z), show 0 ≤ π ^ 4 / 12 * z ^ 4
      by positivity]

/-- The normalized sine test has an error bound independent of the number
of pairs. No numerical rounding or measured convergence rate enters it. -/
theorem correctedSine (hδ : 0 < δ) (hm : 0 < m) :
    |corrected δ m signal (1/2) - π ^ 2| ≤ π ^ 4 / 12 * δ ^ 2 :=
  normalized_rate _ _ _ _ _ (fun j _ => (weightsPositive hδ hm j).le)
    (momentPositive hδ hm) (support hδ hm) (by positivity) (fun z _ => signalError z)

lemma cosLowerSixth (y : ℝ) : 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ cos y := by
  by_cases hy : y = 0
  · simp [hy]
  have h := Real.sum_lt_cos hy (n := 4) (by decide) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

lemma signalRemainder (z : ℝ) :
    |pair signal (1/2) z - (π ^ 2 * z ^ 2 + -(π ^ 4 / 12) * z ^ 4)| ≤
      π ^ 6 / 360 * z ^ 6 := by
  rw [signalPair]
  apply abs_le.mpr
  constructor
  · linarith only [cos_le_one_sub_sq_div_two_add_pow_four (π * z),
      show 0 ≤ π ^ 6 / 360 * z ^ 6 by positivity]
  · linarith only [cosLowerSixth (π * z)]

def coefficient (m : ℕ) : ℝ := π ^ 4 / 12 * (3 / 5 - 7 / (20 * (m : ℝ) ^ 2))

theorem coefficientPositive (hm : 0 < m) : 0 < coefficient m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have hmc : 0 < (m : ℝ) := zero_lt_one.trans_le hm'
  apply mul_pos (by positivity)
  field_simp
  linarith only [hs]

/-- The leading coefficient of the corrected error, with an explicit
fourth-order bound on the remainder for any number of midpoint pairs. -/
theorem sineExpansion (hδ : 0 < δ) (hm : 0 < m) :
    |corrected δ m signal (1/2) - (π ^ 2 - coefficient m * δ ^ 2)| ≤ π ^ 6 / 360 * δ ^ 4 := by
  have h := normalized_expansion _ _ _ signal (1/2) (K := π ^ 6 / 360)
    (v := π ^ 2) (a := -(π ^ 4 / 12))
    (fun j _ => (weightsPositive hδ hm j).le) (momentPositive hδ hm)
    (support hδ hm) (by positivity) (fun z _ => signalRemainder z)
  rw [fourthRatio hδ hm, neg_mul, ← mul_assoc, ← sub_eq_add_neg] at h
  exact h

/-- The right-hand side used by the demo really is the negative second
derivative of the chosen signal at the center. -/
theorem localTarget : -(deriv (deriv signal) (1/2)) = π ^ 2 := by
  have hd : deriv signal = fun x => cos (π * x) * π := by
    ext x
    change deriv (fun y => sin (π * y)) x = _
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul π).sin.deriv
  rw [hd, ((((hasDerivAt_id' (1/2 : ℝ)).const_mul π).cos).mul_const π).deriv]
  rw [show π * (1/2) = π / 2 by ring, sin_pi_div_two]
  ring

/-- Exact counterpart of the continuum comparison column in the demo. -/
theorem continuousSine (hδ : 0 < δ) :
    (∫ z in (0 : ℝ)..δ, 2 * density δ * pair signal (1/2) z) =
      6 / δ ^ 2 * (1 - sin (π * δ) / (π * δ)) := by
  have hc : Continuous (fun z => 2 * cos (π * z)) :=
    continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))
  simp only [signalPair]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left cos pi_ne_zero, integral_cos,
    smul_eq_mul, smul_eq_mul, mul_zero, sin_zero, density]
  field_simp
  ring

/-- Convert the explicit bound into a right-hand limit as the horizon shrinks. -/
private theorem limitOfSquare {f : ℝ → ℝ} {a K : ℝ}
    (h : ∀ δ > 0, |f δ - a| ≤ K * δ ^ 2) :
    Tendsto f (𝓝[>] 0) (𝓝 a) := by
  have hc : Continuous (fun δ : ℝ => K * δ ^ 2) := continuous_const.mul (continuous_id.pow 2)
  have h0 : Tendsto (fun δ : ℝ => K * δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hc.tendsto 0)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (Real.dist_eq _ _).trans_le (h δ hδ)

theorem correctedLimit (hm : 0 < m) :
    Tendsto (fun δ => corrected δ m signal (1/2)) (𝓝[>] 0) (𝓝 (π ^ 2)) :=
  limitOfSquare (K := π ^ 4 / 12) fun _ hδ => correctedSine hδ hm

/-- Without the second-moment correction a fixed number of opposite pairs
leaves a strictly positive limiting error. -/
theorem rawErrorLimit (hm : 0 < m) :
    Tendsto (fun δ => |raw δ m signal (1/2) - π ^ 2|)
      (𝓝[>] 0) (𝓝 (π ^ 2 / (4 * (m : ℝ) ^ 2))) := by
  have h := (((correctedLimit hm).const_mul (1 - 1 / (4 * (m : ℝ) ^ 2))).sub
    (tendsto_const_nhds (x := π ^ 2))).abs
  rw [show (1 - 1 / (4 * (m : ℝ) ^ 2)) * π ^ 2 - π ^ 2 =
    -(π ^ 2 / (4 * (m : ℝ) ^ 2)) by ring, abs_neg, abs_of_nonneg (by positivity)] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact congrArg (fun v => |v - π ^ 2|) (raw_eq hδ hm signal (1/2)).symm

def sineError (δ : ℝ) (m : ℕ) : ℝ := |corrected δ m signal (1/2) - π ^ 2|

/-- For every positive horizon the exact-real error is strictly positive.
In particular the logarithm in the order calculation has a positive argument. -/
theorem sineErrorPositive (hδ : 0 < δ) (hm : 0 < m) : 0 < sineError δ m := by
  apply abs_pos.mpr
  apply (sub_neg.mpr _).ne
  rw [corrected, normalized, div_lt_iff₀ (momentPositive hδ hm), mul_comm,
    ← eval_power, stencil, Quadrature.eval, Quadrature.eval]
  apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne')
  intro j _
  apply mul_lt_mul_of_pos_left _ (weightsPositive hδ hm j)
  rw [signalPair]
  have hz : 0 < π * offset δ m j := by unfold offset; positivity
  have h := Real.sum_lt_cos hz.ne' (n := 2) (by decide) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem scaledError (hδ : 0 < δ) (hm : 0 < m) :
    |sineError δ m / δ ^ 2 - coefficient m| ≤ π ^ 6 / 360 * δ ^ 2 := by
  have hs := sq_pos_of_pos hδ
  have hd := abs_abs_sub_abs_le (π ^ 2 - corrected δ m signal (1/2)) (δ ^ 2 * coefficient m)
  rw [abs_of_pos (mul_pos hs (coefficientPositive hm))] at hd
  rw [sineError, div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs,
    abs_sub_comm (corrected δ m signal (1/2)) (π ^ 2)]
  refine hd.trans ?_
  rw [show π ^ 2 - corrected δ m signal (1/2) - δ ^ 2 * coefficient m =
    -(corrected δ m signal (1/2) - (π ^ 2 - coefficient m * δ ^ 2)) by ring, abs_neg,
    show π ^ 6 / 360 * δ ^ 2 * δ ^ 2 = π ^ 6 / 360 * δ ^ 4 by ring]
  exact sineExpansion hδ hm

theorem scaledErrorLimit (hm : 0 < m) :
    Tendsto (fun δ => sineError δ m / δ ^ 2) (𝓝[>] 0) (𝓝 (coefficient m)) :=
  limitOfSquare (K := π ^ 6 / 360) fun _ hδ => scaledError hδ hm

theorem errorRatioLimit (hm : 0 < m) :
    Tendsto (fun δ => sineError δ m / sineError (δ/2) m) (𝓝[>] 0) (𝓝 4) := by
  have half : Tendsto (fun δ : ℝ => δ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        ((continuous_id.div_const (2 : ℝ)).tendsto 0)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact half_pos hδ
  have h := ((scaledErrorLimit hm).div ((scaledErrorLimit hm).comp half)
    (coefficientPositive hm).ne').const_mul 4
  rw [div_self (coefficientPositive hm).ne', mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  change 4 * (sineError δ m / δ ^ 2 / (sineError (δ/2) m / (δ/2) ^ 2)) =
    sineError δ m / sineError (δ/2) m
  rw [div_div_div_comm, show δ ^ 2 / (δ / 2) ^ 2 = 4 by field_simp; ring]
  exact mul_div_cancel₀ _ (by norm_num)

/-- The base-two logarithm of the error ratio for consecutive halvings. -/
theorem observedOrderLimit (hm : 0 < m) :
    Tendsto (fun δ => log (sineError δ m / sineError (δ/2) m) / log 2)
      (𝓝[>] 0) (𝓝 2) := by
  have h := ((Real.continuousAt_log (by norm_num : (4 : ℝ) ≠ 0)).tendsto.comp
    (errorRatioLimit hm)).div_const (log 2)
  have hlog : log 4 / log 2 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    norm_num
  rw [hlog] at h
  exact h

-- claim: N3-interior-demo@1
/-- For the demo's eight midpoint pairs on each full interior interval at
x = 1/2 with 0 < δ ≤ 1/4, the moment deficit is 1/256. Correction reproduces
the negative second derivative of every quadratic. For sin(πx) we prove a
quadratic error bound and limiting observed order two under horizon halving.
The uncorrected absolute error tends to π²/256. This exact-real calculation
does not cover floating-point rounding, boundary conditions, scheme (36),
or convergence of solutions to the paper's Neumann problem. -/
theorem interiorDemo (hδ : 0 < δ) (hsmall : δ ≤ 1/4) :
    (∀ j ∈ Finset.range 8, 1/2 - offset δ 8 j ∈ Set.Icc 0 1 ∧
      1/2 + offset δ 8 j ∈ Set.Icc 0 1) ∧
    (∫ z in -δ..δ, density δ * z ^ 2) = 1 ∧
    moment 2 (Finset.range 8) (weight δ 8) (offset δ 8) = 1 - 1 / 256 ∧
    (∀ a b c : ℝ, corrected δ 8 (fun y => a * y ^ 2 + b * y + c) (1/2) = -(2 * a)) ∧
    -(deriv (deriv signal) (1/2)) = π ^ 2 ∧
    0 < sineError δ 8 ∧ sineError δ 8 ≤ π ^ 4 / 12 * δ ^ 2 ∧
    Tendsto (fun r => log (sineError r 8 / sineError (r/2) 8) / log 2) (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun r => |raw r 8 signal (1/2) - π ^ 2|) (𝓝[>] 0) (𝓝 (π ^ 2 / 256)) := by
  have h8 : 0 < (8 : ℕ) := by decide
  refine ⟨?_, continuousMoment hδ, ?_, fun a b c => correctedQuadratic hδ h8 a b c (1/2),
    localTarget, sineErrorPositive hδ h8, correctedSine hδ h8, observedOrderLimit h8, ?_⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := abs_le.mp (support hδ h8 j hj)
    constructor <;> constructor <;> linarith
  · rw [secondMoment hδ h8]
    norm_num
  · have h := rawErrorLimit h8
    norm_num at h
    exact h

#print axioms secondMoment
#print axioms correctedQuadratic
#print axioms continuousMoment
#print axioms continuousSine
#print axioms localTarget
#print axioms scaledErrorLimit
#print axioms interiorDemo

end NonLocalLib.Application.N3Interior
