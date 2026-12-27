module

public import NonLocalLib.Application.I6GradedRitz
public import NonLocalLib.Application.I6GradedPolygon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the horizontal projection error cell by cell
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Base
variable (B : Base H F)

variable [CompleteSpace H] [CompleteSpace F]
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {K : ℝ}


omit [CompleteSpace F] in
theorem point_map (P : F →L[ℝ] F) (u v : F) (a b y : ℝ) :
    point a b y (P u) (P v) = P (point a b y u v) := by
  simp [point]

omit [CompleteSpace F] in
theorem velocity_map (P : F →L[ℝ] F) (u v : F) (a b : ℝ) :
    velocity a b (P u) (P v) = P (velocity a b u v) := by
  simp [velocity]

variable {B}

theorem Ritz.cell_le (R : B.Ritz U K) (S : Finset ℕ) (d f : ℕ → ℝ) (s a b : ℝ) (hy : 0 ≤ y) :
    B.cell s a b (residual U (B.series S d)) (residual U (B.series S f)) y ≤
      K^2 * ∑ i ∈ S, B.e i * cost s (B.e i) a b (d i) (f i) y := by
  rw [cell,point_map,velocity_map,B.series_velocity,B.series_point]
  have h := pow_le_pow_left₀ (norm_nonneg _) (R.weak
    (B.series S fun i => (f i - d i) / (b-a))) 2
  rw [mul_pow,B.norm_series] at h
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (R.spectral _ _) h) (Real.rpow_nonneg hy _)).trans_eq
  rw [← mul_add,← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold cost
  ring

theorem Ritz.interval_le (R : B.Ritz U K) (S : Finset ℕ) (d f : ℕ → ℝ)
    (hs : s ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, B.cell s a b (residual U (B.series S d)) (residual U (B.series S f)) x) ≤
      K^2 * ∑ i ∈ S, B.e i * work s (B.e i) a b (d i) (f i) := by
  let g (i : ℕ) (y : ℝ) := B.e i * cost s (B.e i) a b (d i) (f i) y
  have hg (i : ℕ) (_ : i ∈ S) : IntervalIntegrable (g i) volume a b :=
    (work_integrable hs _ _ _ _ _).const_mul _
  have hsum : IntervalIntegrable (fun x => ∑ i ∈ S, g i x) volume a b :=
    by simpa only [← Finset.sum_apply] using IntervalIntegrable.sum S hg
  apply (intervalIntegral.integral_mono_on hab (B.cell_integrable hs _ _ _ _)
    (hsum.const_mul (K^2)) (fun x hx => R.cell_le S d f s a b (ha.trans hx.1))).trans_eq
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum hg]
  simp only [g,intervalIntegral.integral_const_mul,work]

end Base

end NonLocalLib.Application.I6.Graded
