module

public import NonLocalLib.Application.N7Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the error in the simultaneous limit without comparing
the mesh width to the interaction radius. All fields are zero outside
the interval with endpoint values immaterial. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7.Aligned
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.SupportedShift

variable {e i r : ℝ → ℝ} {L : ℝ}

lemma residual (a : ErrorField e) (b : ErrorField i) (c : ErrorField r) :
    18 * (∫ x, r x * (e x - i x)) ≤
      1/4 * massSq volume e + massSq volume i + 405 * massSq volume r := by
  let G := fun x => r x * (e x - i x)
  have hg : Integrable G := by
    refine ((a.square.add b.square).add c.square).mono'
      (c.meas.mul (a.meas.sub b.meas)).aestronglyMeasurable ?_
    filter_upwards with x
    change ‖r x * (e x - i x)‖ ≤ e x ^ 2 + i x ^ 2 + r x ^ 2
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith only [sq_nonneg (r x-e x),sq_nonneg (r x+i x),
      sq_nonneg (r x+e x),sq_nonneg (r x-i x),sq_nonneg (e x),sq_nonneg (i x)]
  have point (x : ℝ) : 18 * G x ≤ 1/4 * (e x)^2 + (i x)^2 + 405*(r x)^2 := by
    unfold G
    linarith only [sq_nonneg (e x/2-18*r x),sq_nonneg (i x+9*r x)]
  have E := a.square.const_mul (1/4:ℝ)
  have R := c.square.const_mul (405:ℝ)
  have k := integral_mono (hg.const_mul (18:ℝ)) ((E.add b.square).add R) point
  rw [integral_const_mul,integral_add' (E.add b.square) R,
    integral_add' E b.square,integral_const_mul,integral_const_mul] at k
  exact k

lemma simultaneous_estimate (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : ∀ᵐ z ∂μ, |z| ≤ 1) (a : ErrorField e) (b : ErrorField i) (c : ErrorField r)
    (lip : ∀ x y, |i x-i y| ≤ L * |x-y|)
    (weak : defect μ e i = moment μ * ∫ x, r x * (e x-i x)) :
    massSq volume e ≤ 72*L^2 + 540 * massSq volume r := by
  have p := moment_pos μ s
  have k := uniform_interpolant μ b lip s
  have m := with_defect μ a b
  rw [weak] at m
  have g := mul_le_mul_of_nonneg_left (residual a b c) p.le
  apply le_of_mul_le_mul_left _ p
  linarith only [lower μ s a,lower μ s b,k,m,g]

-- claim: N7-result-1@2
/-- Contribution (ii), p. 9, in one dimension under residual consistency
and a vanishing Lipschitz bound for interpolation errors. Here e is
u₀−uₕ and i is u₀−Iₕu₀. The test e−i is discrete. A normalized second
moment, not the kernel mass, gives the uniform error comparison. -/
theorem independent_limits (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    [∀ n, NullSingletonClass (μ n)] (s : ∀ n, ∀ᵐ z ∂μ n, |z| ≤ 1)
    (e i r : ℕ → ℝ → ℝ) (L : ℕ → ℝ)
    (a : ∀ n, ErrorField (e n)) (b : ∀ n, ErrorField (i n)) (c : ∀ n, ErrorField (r n))
    (lip : ∀ n x y, |i n x-i n y| ≤ L n * |x-y|)
    (weak : ∀ n, defect (μ n) (e n) (i n) =
      moment (μ n) * ∫ x, r n x * (e n x-i n x))
    (mesh : Tendsto L atTop (𝓝 0))
    (consistency : Tendsto (fun n => massSq volume (r n)) atTop (𝓝 0)) :
    (∀ n, massSq volume (e n) ≤ 72*(L n)^2 + 540 * massSq volume (r n)) ∧
    Tendsto (fun n => Real.sqrt (massSq volume (e n))) atTop (𝓝 0) := by
  have est := fun n => simultaneous_estimate (μ n) (s n) (a n) (b n) (c n) (lip n) (weak n)
  have limit : Tendsto (fun n => 72*(L n)^2 + 540 * massSq volume (r n)) atTop (𝓝 0) := by
    simpa using ((mesh.pow 2).const_mul (72:ℝ)).add (consistency.const_mul (540:ℝ))
  have u := squeeze_zero (fun n => show 0 ≤ massSq volume (e n) from
    integral_nonneg fun _ => sq_nonneg _) est limit
  exact ⟨est,by simpa using u.sqrt⟩

#print axioms independent_limits
end NonLocalLib.Application.N7.Aligned
