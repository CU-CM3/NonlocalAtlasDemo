module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-!
# Finite Hilbert expansions

Cutoff-independent bounds for diagonal multipliers and differences between
two solutions of diagonal systems. No basis completeness assumption is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Spectral
open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E}

/-- Synthesis in a finite family, with a coefficient and real multiplier
per mode. The index set need not contain the zero frequency. -/
def apply (s : Finset ι) (v : ι → E) (f : ι → ℂ) (m : ι → ℝ) : E :=
  ∑ i ∈ s, ((m i : ℂ) * f i) • v i

theorem norm_sq (hv : Orthonormal ℂ v) (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i • v i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_sum]
  have h := hv.inner_sum f f s
  rw [inner_self_eq_norm_sq_to_K] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' (f i)

/-- A uniform scalar estimate transfers to the Hilbert norm. -/
theorem multiplier (hv : Orthonormal ℂ v) (s : Finset ι) (f : ι → ℂ) (m : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ i ∈ s, |m i| ≤ B) :
    ‖apply s v f m‖ ≤ B * ‖∑ i ∈ s, f i • v i‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  unfold apply
  rw [norm_sq hv, mul_pow, norm_sq hv, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm i hi) 2)
    (sq_nonneg _)

/-- The operator error is measured against the same projected load. -/
theorem difference (hv : Orthonormal ℂ v) (s : Finset ι) (f : ι → ℂ) (m n : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ i ∈ s, |m i - n i| ≤ B) :
    ‖apply s v f m - apply s v f n‖ ≤ B * ‖∑ i ∈ s, f i • v i‖ := by
  have h : apply s v f m - apply s v f n = apply s v f (fun i => m i - n i) := by
    unfold apply
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_sub, sub_mul, sub_smul]
  rw [h]
  exact multiplier hv s f _ hB hm

end NonLocalLib.Kernel.Spectral
