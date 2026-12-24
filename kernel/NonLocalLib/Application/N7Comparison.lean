module

public import NonLocalLib.Application.N7Aligned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A projection estimate uniform in the second moment of the kernel.
The rescaled residual is paired against the actual discrete test. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7.Aligned
open Set MeasureTheory Filter NonLocalLib.Kernel.SupportedShift

variable {e i r : ℝ → ℝ} {L : ℝ}

lemma local_jump (a : ErrorField i) (lip : ∀ x y, |i x - i y| ≤ L * |x-y|)
    {z : ℝ} (hz : |z| ≤ 1) :
    jumps volume i z ≤ 3*L^2 * z^2 := by
  let K := Icc (-1:ℝ) 2
  have guard (x : ℝ) (hx : x ∉ K) : edge i z x = 0 := by
    have lt : x < -1 ∨ 2 < x := by
      by_cases h : -1 ≤ x
      · exact Or.inr (lt_of_not_ge fun t => hx ⟨h,t⟩)
      exact Or.inl (lt_of_not_ge h)
    have p : x ∉ Icc (0:ℝ) 1 := by
      intro b
      rcases lt with h|h <;> linarith [b.1,b.2]
    have q : x+z ∉ Icc (0:ℝ) 1 := by
      intro b
      rcases lt with h|h <;> linarith [b.1,b.2,(abs_le.mp hz).1,(abs_le.mp hz).2]
    simp [edge,a.zero _ p,a.zero _ q]
  have h (x : ℝ) : edge i z x ≤ L^2 * z^2 := by
    have l := lip (x+z) x
    rw [add_sub_cancel_left] at l
    have k := pow_le_pow_left₀ (abs_nonneg _) l 2
    rwa [sq_abs,mul_pow,sq_abs] at k
  have c : IntegrableOn (fun _ : ℝ => L^2*z^2) K :=
    integrableOn_const (by simp [K])
  rw [jumps,← setIntegral_eq_integral_of_forall_compl_eq_zero guard]
  refine (integral_mono (a.control z).1.integrableOn c h).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]
  norm_num [K,Measure.real,Real.volume_Icc]
  ring

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma uniform_interpolant (a : ErrorField i) (lip : ∀ x y, |i x-i y| ≤ L * |x-y|)
    (s : ∀ᵐ z ∂μ, |z| ≤ 1) : energy μ i ≤ 3*L^2 * moment μ := by
  have k : Integrable (fun z : ℝ => z^2) μ := by
    refine (integrable_const (1:ℝ)).mono' (continuous_id.pow 2).aestronglyMeasurable ?_
    filter_upwards [s] with z h
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow 2)
  rw [as_rows μ a,moment,← integral_const_mul]
  refine integral_mono_ae (squares μ a).integral_prod_left (k.const_mul _) ?_
  filter_upwards [s] with z hz
  exact local_jump a lip hz

end NonLocalLib.Application.N7.Aligned
