module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Tight increments, modulus decay and unit stable clocks

Meerschaert and Scheffler, J. Appl. Probab. 41 (2004), PDF
pp. 8–9, 11–13 and 15, DOI 10.1239/jap/1091543414. Related
models based on the journal text. The archived digest was not
independently matched.
-/

public section
namespace NonLocalLib.Application.H3Scaling
open MeasureTheory Real Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω]

-- claim: H3-t4-1@1
/-- Transfer uniform tightness of normalized blocks to the
short-time increment bound used in (4.1). A block of length m
has a normalization loss at most C (m/n)^p. For time increments
of width h one uses m/n ≤ h + 1/n. The matrix estimate and
identification in law of the independent block are inputs. -/
theorem tight_blocks (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ)
    {C p ε R : ℝ} {δ : ENNReal}
    (hc : 0 < C) (hp : 0 < p) (he : 0 < ε) (hr : 0 < R)
    (tight : ∀ m, μ {ω | R < |Y m ω|} ≤ δ)
    (bound : ∀ n m, 0 < n → m ≤ n → ∀ ω,
      |X n m ω| ≤ C * ((m:ℝ)/n)^p * |Y m ω|) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ)/n ≤ h + 1/(n:ℝ) →
      μ {ω | ε < |X n m ω|} ≤ δ := by
  let r := min 1 ((ε / (C*R))^(p⁻¹))
  have hr' : 0 < r := by unfold r; positivity
  refine ⟨r/2, half_pos hr', ?_⟩
  have small : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [small.eventually (gt_mem_nhds (half_pos hr')),
    eventually_gt_atTop 0] with n hn hn' m hm
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hm' : (m:ℝ)/n ≤ r := by linarith
  have hmn : m ≤ n := by
    have h := (div_le_one hn₀).mp (hm'.trans (min_le_left _ _))
    exact_mod_cast h
  have hv := rpow_le_rpow (show 0 ≤ (m:ℝ)/n by positivity)
    (hm'.trans (min_le_right _ _)) hp.le
  rw [rpow_inv_rpow (by positivity) hp.ne'] at hv
  have H := (le_div_iff₀ (mul_pos hc hr)).mp hv
  refine (measure_mono ?_).trans (tight m)
  intro ω hω
  change ε < |X n m ω| at hω
  change R < |Y m ω|
  by_contra! h
  linarith [bound n m hn' hmn ω, mul_le_mul_of_nonneg_left h
    (show 0 ≤ C * ((m:ℝ)/n)^p by positivity)]

#print axioms tight_blocks

-- claim: H3-t4-3@1
/-- A polynomial lower bound on the modulus excludes an
exponential modulus along a putative stable scaling orbit.
The model requires an actual modulus estimate and makes no
assumption that a complex characteristic exponent is real.
The orbit bounds and probability law remain to be proved. -/
theorem no_stable_orbit (F : ℝ → ℂ) {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (lower : ∀ᶠ r in atTop, a ≤ r^p * ‖F r‖) :
    ¬ (∀ᶠ r in atTop, ‖F r‖ = exp (-b*r)) := by
  intro hs
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb
  apply ha.not_ge
  apply ge_of_tendsto h
  filter_upwards [lower, hs] with r hr hr'
  rwa [hr'] at hr

#print axioms no_stable_orbit

-- claim: H3-t5-1@1
/-- Unit-normalization model. If the inverse-clock survival
probability is μ(Dᵣ < t) and Dᵣ has transform exp(−r s^β),
compute the time Laplace transform of that survival probability.
The hypotheses include Fubini integrability. This only addresses
the clock in the mixture, not the generator or the PDE. -/
theorem clock_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (S : ℝ → ℝ) {s r β : ℝ}
    (hs : 0 < s) (hm : Measurable D)
    (survival : ∀ t, S t = μ.real {ω | D ω < t})
    (law : (∫ ω, exp (-s * D ω) ∂μ) = exp (-r*s^β))
    (hi : Integrable (Function.uncurry (fun t ω =>
      (Ioi (D ω)).indicator (fun u => exp (-s*u)) t)) (volume.prod μ)) :
    (∫ t, exp (-s*t) * S t) = exp (-r*s^β) / s := by
  have h (t : ℝ) : exp (-s*t) * S t =
      ∫ ω, (Ioi (D ω)).indicator (fun u => exp (-s*u)) t ∂μ := by
    have he (ω : Ω) : (Ioi (D ω)).indicator (fun u => exp (-s*u)) t =
        {ω | D ω < t}.indicator (fun _ => exp (-s*t)) ω := by simp [indicator]
    simp_rw [he]
    rw [integral_indicator (measurableSet_lt hm measurable_const),
      setIntegral_const, smul_eq_mul, survival, mul_comm]
  simp_rw [h]
  rw [integral_integral_swap hi]
  have e (ω : Ω) : (∫ t, (Ioi (D ω)).indicator (fun u => exp (-s*u)) t) =
      exp (-s*D ω) / s := by
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hs), neg_div_neg_eq]
  simp_rw [e]
  rw [integral_div, law]

#print axioms clock_tail

end NonLocalLib.Application.H3Scaling
