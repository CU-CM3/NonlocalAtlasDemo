module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation of finite spectral moments

The same constant interpolates positive and negative powers. This
argument does not require a lower bound on the frequencies.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SpectralMoment
open Finset
variable {ι : Type*} {K R t : ℝ}

theorem tangent (hK : 0 < K) (ht : t ∈ Set.Icc (0:ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    x^t ≤ (K^t)^2 * ((1-t) + (t/K^2)*x) := by
  have hh : -1 ≤ x/K^2-1 := by linarith [div_nonneg hx (sq_nonneg K)]
  have hb := rpow_one_add_le_one_add_mul_self hh ht.1 ht.2
  rw [show 1+(x/K^2-1) = x/K^2 by ring,Real.div_rpow hx (sq_nonneg _),
    ← Real.rpow_natCast_mul hK.le, mul_comm ((2:ℕ):ℝ),Real.rpow_mul_natCast hK.le] at hb
  have he := (div_le_iff₀ (by positivity)).mp hb
  exact he.trans_eq (by field_simp; ring)

theorem interpolate (hK : 0 < K) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (I : Finset ι) (freq u : ι → ℝ) (hp : ∀ i, 0 ≤ freq i)
    (h₀ : ∑ i ∈ I, u i ^ 2 ≤ R^2)
    (h₁ : ∑ i ∈ I, freq i * u i ^ 2 ≤ (K*R)^2) :
    ∑ i ∈ I, (freq i)^t * u i ^ 2 ≤ (K^t * R)^2 := by
  calc
    _ ≤ ∑ i ∈ I, (K^t)^2 * ((1-t) * u i^2 + (t/K^2) * (freq i * u i^2)) := by
      apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_right (tangent hK ht (hp i)) (sq_nonneg (u i))).trans_eq (by ring)
    _ ≤ (K^t)^2 * ((1-t)*R^2 + (t/K^2) * (K*R)^2) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left h₁ (div_nonneg ht.1 (sq_nonneg _)))) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem weighted_pair (I : Finset ι) (w u v : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ i ∈ I, u i * v i)^2 ≤ (∑ i ∈ I, w i * (u i)^2) *
      ∑ i ∈ I, (w i)⁻¹ * (v i)^2 := by
  have eq (i : ι) : (√(w i) * u i) * ((√(w i))⁻¹ * v i) = u i * v i := by
    have h := Real.sqrt_pos.mpr (hw i)
    field_simp
  have eq₁ (i : ι) : (√(w i)*u i)^2 = w i * (u i)^2 := by
    rw [mul_pow,Real.sq_sqrt (hw i).le]
  have eq₂ (i : ι) : ((√(w i))⁻¹ * v i)^2 = (w i)⁻¹ * (v i)^2 := by
    rw [mul_pow,inv_pow,Real.sq_sqrt (hw i).le]
  simpa only [eq,eq₁,eq₂] using
    sum_mul_sq_le_sq_mul_sq I (fun i => √(w i) * u i) (fun i => (√(w i))⁻¹ * v i)

#print axioms weighted_pair
#print axioms tangent
#print axioms interpolate

end NonLocalLib.Kernel.SpectralMoment
