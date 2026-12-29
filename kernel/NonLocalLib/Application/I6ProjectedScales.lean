module
public import NonLocalLib.Kernel.SpectralMoment
public import NonLocalLib.Kernel.ProjectedTrace
public import NonLocalLib.Application.I6GradedMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Positive and negative spectral scales of the base space

All powers on the left use the eigenvalues of the operator on the
original domain. The finite element subspace enters through L², not
through a separate discrete spectrum.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Base
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

open NonLocalLib.Kernel.SpectralMoment

variable {x y : H} {t : ℝ}

theorem interpolate_sob (ht : t ∈ Icc (0:ℝ) 1) (hK : 0 < K)
    (hx : B.sob 1 x (K*‖x‖)) : B.sob t x (K^t*‖x‖) := by
  refine ⟨by positivity,fun I => ?_⟩
  apply interpolate hK ht I B.e (B.coeff x) (fun i => (B.e_pos i).le)
  · simpa only [coeff,Real.rpow_zero,one_mul] using (B.at_zero x).2 I
  · simpa only [coeff,Real.rpow_one] using hx.2 I

theorem negative_one [CompleteSpace F] [CompleteSpace H] (B : Base H F) (x : H) :
    B.sob (-1) x ‖B.inc.adjoint x‖ := by
  refine ⟨norm_nonneg _,fun I => ?_⟩
  let d (i : ℕ) := (B.e i)⁻¹ * B.coeff x i
  let u := B.series I d
  have hs : ‖u‖^2 = ∑ i ∈ I, (B.e i)^(-1:ℝ) * ⟪B.basis i,x⟫^2 := by
    rw [show u = _ from rfl,B.norm_series]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := B.e_pos i
    unfold d coeff
    rw [Real.rpow_neg_one]
    field_simp
  have hp : ⟪B.inc.adjoint x,u⟫ = ‖u‖^2 := by
    rw [hs,B.inc.adjoint_inner_left,show u = B.series I d from rfl,B.image_series,B.load_inner]
    apply Finset.sum_congr rfl
    intro i _
    unfold d coeff
    rw [Real.rpow_neg_one]
    ring
  have h := sq_nonneg ‖B.inc.adjoint x-u‖
  rw [norm_sub_sq_real,hp] at h
  rw [← hs]
  linarith

theorem interpolate_negative (ht : t ∈ Icc (0:ℝ) 1) (hK : 0 < K)
    (hx : B.sob (-1) x (K*‖x‖)) : B.sob (-t) x (K^t*‖x‖) := by
  refine ⟨by positivity,fun I => ?_⟩
  have h₀ := (B.at_zero x).2 I
  have h₁ := hx.2 I
  simp only [Real.rpow_zero,one_mul] at h₀
  simp only [Real.rpow_neg_one] at h₁
  have he (i : ℕ) : ((B.e i)⁻¹)^t = (B.e i)^(-t) := by
    rw [Real.inv_rpow (B.e_pos i).le,Real.rpow_neg (B.e_pos i).le]
  simpa only [he,coeff] using interpolate hK ht I (fun i => (B.e i)⁻¹) (B.coeff x)
    (fun i => (inv_pos.mpr (B.e_pos i)).le) h₀ h₁

theorem pair_dual (hx : B.sob t x R) (hy : B.sob (-t) y K) : ⟪y,x⟫ ≤ R*K := by
  have ht := ((innerSL ℝ y).continuous.tendsto x).comp (B.load_limit x)
  apply le_of_tendsto ht (Eventually.of_forall _)
  intro I
  change ⟪y,B.load I (B.coeff x)⟫ ≤ _
  rw [B.load_inner]
  apply le_of_sq_le_sq _ (mul_nonneg hx.1 hy.1)
  rw [mul_pow]
  apply (weighted_pair I (fun i => (B.e i)^t) (B.coeff x) (B.coeff y)
    (fun i => Real.rpow_pos_of_pos (B.e_pos i) _)).trans
  have h (i : ℕ) : ((B.e i)^t)⁻¹ = (B.e i)^(-t) :=
    (Real.rpow_neg (B.e_pos i).le _).symm
  simp only [h,coeff]
  apply mul_le_mul (hx.2 I) (hy.2 I) _ (sq_nonneg _)
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (B.e_pos i).le _) (sq_nonneg _)

#print axioms interpolate_sob
#print axioms negative_one
#print axioms interpolate_negative
#print axioms pair_dual

end NonLocalLib.Application.I6.Graded.Base
