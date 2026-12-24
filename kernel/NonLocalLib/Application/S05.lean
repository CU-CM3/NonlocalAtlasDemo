module

public import NonLocalLib.Kernel.Directional
public import NonLocalLib.Kernel.Consistency
public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transition consistency and energy comparison for the S05 abstract

The first measure is the positive half-kernel restricted to the tail
between x and the horizon. The second measure is a measure on bonds
whose endpoints are both in the reconstructed part of the model.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.Directional

namespace NonLocalLib.Application.S05

/-- Effective coefficient after Taylor expansion. -/
def coefficient (ν : Measure ℝ) (x : ℝ) :=
  1 - (∫ s, s ^ 2 ∂ν) + 2 * x * (∫ s, s ∂ν)

/-- Transition operator with the local flux derivative written in
terms of the two tail moments. The inputs d and q are the first and
second derivatives of v at x. -/
def mixed (ν : Measure ℝ) (v : ℝ → ℝ) (x d q : ℝ) :=
  2 * (∫ s, v (x - s) - v x ∂ν) +
    (1 - 2 * (∫ s, s ^ 2 ∂ν) + 2 * x * (∫ s, s ∂ν)) * q + 2 * (∫ s, s ∂ν) * d

theorem patch (ν : Measure ℝ) (x a b : ℝ) :
    mixed ν (fun t => a * t + b) x a 0 = 0 := by
  have eq (s : ℝ) : a * (x - s) + b - (a * x + b) = -a * s := by ring
  simp only [mixed, eq]
  rw [integral_const_mul]
  ring

-- claim: S05-result-1@1
/-- Model of patch consistency, guided by Lemma 2.2 and Corollary 2.1 of
the separate 2017 preprint. Using a positive tail measure, its second
moment and the flux formula in mixed, prove exact affine cancellation,
the coefficient bounds and a uniform Taylor error. Derivation of the flux
from geometric reconstruction and the maximum principle remain open. -/
theorem transition (ν : Measure ℝ) {x δ M : ℝ} (hx : 0 < x) (hxδ : x ≤ δ)
    (tail : ∀ᵐ s ∂ν, s ∈ Icc x δ)
    (hi : Integrable (fun s => s ^ 2) ν) (hm : (∫ s, s ^ 2 ∂ν) ≤ 1 / 2)
    (v : ℝ → ℝ) (hv : ContDiff ℝ 3 v) (hM : 0 ≤ M)
    (bound : ∀ t, ‖iteratedFDeriv ℝ 3 v t‖ ≤ M) :
    (∀ a b, mixed ν (fun t => a * t + b) x a 0 = 0) ∧
    coefficient ν x ∈ Icc (1 / 2) (3 / 2) ∧
    |mixed ν v x (fderiv ℝ v x 1) (quad v x 1) - coefficient ν x * quad v x 1| ≤
      M / 2 * δ := by
  have first : Integrable (fun s => s) ν := by
    apply (hi.div_const x).mono' continuous_id.aestronglyMeasurable
    filter_upwards [tail] with s hs
    have pos := hx.trans_le hs.1
    rw [id, Real.norm_eq_abs, abs_of_pos pos, le_div_iff₀ hx, sq]
    exact mul_le_mul_of_nonneg_left hs.1 pos.le
  refine ⟨patch ν x, ?_, ?_⟩
  · have pos : 0 ≤ ∫ s, s ∂ν :=
      integral_nonneg_of_ae (tail.mono (fun s hs => hx.le.trans hs.1))
    have minor : x * (∫ s, s ∂ν) ≤ ∫ s, s ^ 2 ∂ν := by
      rw [← integral_const_mul]
      apply integral_mono_ae (first.const_mul x) hi
      filter_upwards [tail] with s hs
      rw [sq]
      exact mul_le_mul_of_nonneg_right hs.1 (hx.le.trans hs.1)
    unfold coefficient
    exact ⟨by linarith only [mul_nonneg hx.le pos, hm], by linarith only [minor, hm]⟩
  · let d := fderiv ℝ v x 1
    let q := quad v x 1
    let r (s : ℝ) := v (x - s) - v x - -d * s - (q / 2) * s ^ 2
    have estimate : ∀ᵐ s ∂ν, |r s| ≤ (M / 2 * δ) * s ^ 2 := by
      filter_upwards [tail] with s hs
      have pos := hx.trans_le hs.1
      have h := remainder hv bound x ((-s) • (1 : ℝ))
      rw [quad_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_one,
        ← sub_eq_add_neg, Real.norm_eq_abs, abs_neg, abs_of_pos pos] at h
      have eq : r s = v (x - s) - v x - -s * fderiv ℝ v x 1 -
          (-s) ^ 2 * quad v x 1 / 2 := by unfold r d q; ring
      rw [eq]
      refine h.trans ?_
      rw [pow_succ, ← mul_assoc, mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs.2 (by positivity)) (sq_nonneg _)
    have meas : Continuous r := by unfold r; have := hv.continuous; fun_prop
    have ir : Integrable r ν := (hi.const_mul (M / 2 * δ)).mono'
      meas.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using estimate)
    have nonneg : 0 ≤ M / 2 * δ := mul_nonneg (by positivity) (hx.le.trans hxδ)
    have rem := Consistency.integral_bound (μ := ν) (w := fun _ => 1) (r := fun s => s)
      (f := r) nonneg (by simpa only [one_mul] using hi) (M := 1 / 2) (by simpa only [one_mul] using hm)
      (by simpa only [one_mul] using estimate)
    have ident (s : ℝ) : v (x - s) - v x = r s + -d * s + q / 2 * s ^ 2 := by
      unfold r; ring
    have cancel : mixed ν v x d q - coefficient ν x * q = 2 * (∫ s, r s ∂ν) := by
      unfold mixed coefficient
      simp only [ident]
      have hsum : Integrable (fun s => r s + -d * s) ν := ir.add (first.const_mul (-d))
      rw [integral_add hsum (hi.const_mul (q / 2)),
        integral_add ir (first.const_mul (-d)), integral_const_mul, integral_const_mul]
      ring
    change |mixed ν v x d q - coefficient ν x * q| ≤ _
    rw [cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [rem]

/-- A segment with average slope d has mean square slope at least d². -/
theorem segment (g : ℝ → ℝ) (hg : Continuous g) (d : ℝ)
    (mean : (∫ t in (0 : ℝ)..1, g t) = d) :
    d ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 := by
  have unit : (∫ _t in (0 : ℝ)..1, d ^ 2) = d ^ 2 := by simp
  have pos : 0 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 - 2 * d * g t + d ^ 2 := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    linarith only [sq_nonneg (g t - d)]
  rw [intervalIntegral.integral_add (by exact (show Continuous
        (fun t => g t ^ 2 - 2 * d * g t) by fun_prop).intervalIntegrable _ _)
      (intervalIntegrable_const),
    intervalIntegral.integral_sub (f := fun t => g t ^ 2) (g := fun t => 2 * d * g t)
      ((hg.pow 2).intervalIntegrable _ _) (((continuous_const (y := 2 * d)).mul hg).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, mean, unit] at pos
  linarith only [pos]

-- claim: S05-result-2@1
/-- Model for the stability argument of the abstract and the separate
preprint, §3. A bond increment is the mean of the derivative along its
segment. The reconstructed energy dominates the original energy and
inherits its coercivity, yielding a unique bounded solution. The bond
representation, Poincaré estimate and integrability on the completed
function space remain input assumptions. -/
theorem stability {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace X] (μ : Measure X)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (base : E → ℝ)
    (grad : E → X → ℝ → ℝ) (edge : E → X → ℝ)
    (cont : ∀ v x, Continuous (grad v x))
    (mean : ∀ v x, (∫ t in (0 : ℝ)..1, grad v x t) = edge v x)
    (i₁ : ∀ v, Integrable (fun x => edge v x ^ 2) μ)
    (i₂ : ∀ v, Integrable (fun x => ∫ t in (0 : ℝ)..1, grad v x t ^ 2) μ)
    {c : ℝ} (hc : 0 < c)
    (poincare : ∀ v, c * ‖v‖ ^ 2 ≤ base v + ∫ x, edge v x ^ 2 ∂μ)
    (localPart : ∀ v, base v + (∫ x, (∫ t in (0 : ℝ)..1, grad v x t ^ 2) ∂μ) ≤ B v v)
    (f : StrongDual ℝ E) :
    (∀ v, base v + (∫ x, edge v x ^ 2 ∂μ) ≤ B v v) ∧
      ∃! u, (∀ v, B u v = f v) ∧ ‖u‖ ≤ ‖f‖ / c := by
  have dominates (v : E) : base v + (∫ x, edge v x ^ 2 ∂μ) ≤ B v v := by
    apply le_trans _ (localPart v)
    exact add_le_add_right (integral_mono (i₁ v) (i₂ v) fun x =>
      segment _ (cont v x) _ (mean v x)) _
  have coercive (v : E) := (poincare v).trans (dominates v)
  have hB : IsCoercive B := ⟨c, hc, fun v => by simpa only [sq, mul_assoc] using coercive v⟩
  exact ⟨dominates, Variational.solve B hB f,
    ⟨Variational.solve_apply B hB f, Variational.solve_norm_le B hB f hc coercive⟩,
    fun _ h => Variational.eq_solve B hB f h.1⟩

#print axioms transition
#print axioms stability

end NonLocalLib.Application.S05
