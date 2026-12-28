module

public import NonLocalLib.Kernel.Isotropic
public import NonLocalLib.Kernel.SliceRadial
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Radial variance without a positivity assumption on the total mass -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {J : ℝ → ℝ} {K C : ℝ} {U : Set (Body d)}

open Module Metric MeasureTheory.Measure NonLocalLib.Kernel.Isotropic

variable {k : ℝ → ℝ}

theorem unscaled_variance (k : ℝ → ℝ) {q : Body d} (hq : ‖q‖ = 1) (x : Body d) :
    (∫ z : Body d, k ‖z‖ * ⟪x,z⟫^2) = ‖x‖^2 * ∫ z : Body d, k ‖z‖ * ⟪q,z⟫^2 := by
  have h : ‖x‖ = ‖‖x‖ • q‖ := by rw [norm_smul,norm_norm,hq,mul_one]
  rw [variance k h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [real_inner_smul_left]
  ring

theorem unscaled_product (k : ℝ → ℝ)
    (hi : ∀ u : Body d, Integrable (fun z : Body d => k ‖z‖ * ⟪u,z⟫^2))
    {q : Body d} (hq : ‖q‖ = 1) (x y : Body d) :
    (∫ z : Body d, k ‖z‖ * (⟪x,z⟫*⟪y,z⟫)) =
      ⟪x,y⟫ * ∫ z : Body d, k ‖z‖ * ⟪q,z⟫^2 := by
  have hs (z : Body d) : k ‖z‖ * ⟪x+y,z⟫^2 - k ‖z‖ * ⟪x-y,z⟫^2 =
      4 * (k ‖z‖ * (⟪x,z⟫*⟪y,z⟫)) := by
    rw [inner_add_left,inner_sub_left]
    ring
  have eq := integral_sub (hi (x+y)) (hi (x-y))
  simp_rw [hs,integral_const_mul,unscaled_variance k hq (x+y),unscaled_variance k hq (x-y),
    norm_add_sq_real,norm_sub_sq_real] at eq
  linarith only [eq]

theorem unscaled_trace (k : ℝ → ℝ)
    (hi : ∀ u : Body d, Integrable (fun z : Body d => k ‖z‖ * ⟪u,z⟫^2))
    {q : Body d} (hq : ‖q‖ = 1) :
    d * (∫ z : Body d, k ‖z‖ * ⟪q,z⟫^2) = ∫ z : Body d, k ‖z‖ * ‖z‖^2 := by
  let B := stdOrthonormalBasis ℝ (Body d)
  calc
    _ = ∑ _i : Fin (finrank ℝ (Body d)), ∫ z : Body d, k ‖z‖ * ⟪q,z⟫^2 := by simp [Body]
    _ = ∑ i, ∫ z : Body d, k ‖z‖ * ⟪B i,z⟫^2 :=
      Finset.sum_congr rfl fun i _ => variance k (hq.trans (B.orthonormal.1 i).symm)
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => hi (B i))]
      simp_rw [← Finset.mul_sum,B.sum_sq_inner_right]

#print axioms unscaled_variance
#print axioms unscaled_product
#print axioms unscaled_trace
end NonLocalLib.Kernel.SliceLimit
