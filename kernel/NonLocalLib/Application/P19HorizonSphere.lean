module

public import NonLocalLib.Application.P19HorizonCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive lower bound uniform over all directions and displacements
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


variable {μ : Measure (Space n)} [IsFiniteMeasure μ]

theorem cov_min [NeZero n] (h : UnitMass μ) (ha : μ ≪ volume) (hm : μ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : X, c * ‖y‖^2 ≤ covariance μ y := by
  have hs : (sphere (0:X) 1).Nonempty :=
    ⟨EuclideanSpace.basisFun (Fin n) ℝ 0,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _)⟩
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hs (cov_cont h)
  have hw' : w ≠ 0 := fun he => by simp [he] at hw
  refine ⟨_,cov_pos h ha hm hw',?_⟩
  intro y
  by_cases hy : y = 0
  · simp [hy,covariance]
  let u := ‖y‖⁻¹ • y
  have hu : u ∈ sphere (0:X) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜:=ℝ) hy)
  refine (mul_le_mul_of_nonneg_right (hmin hu) (sq_nonneg ‖y‖)).trans_eq ?_
  rw [covariance,covariance,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold u
  rw [← mul_pow,real_inner_smul_left,
    mul_comm _ ‖y‖,mul_inv_cancel_left₀ (norm_pos_iff.mpr hy).ne']

theorem cov_fubini (h : UnitMass μ) (hu : MemLp u 2 volume) :
    Integrable (fun x => covariance μ (u x)) ∧
    (∫ x, covariance μ (u x)) = ∫ ξ, ∫ x, ⟪u x,ξ⟫^2 ∂volume ∂μ := by
  let H := fun z : X × X => ⟪u z.1,z.2⟫^2
  have hj : Integrable H (volume.prod μ) := by
    have hi := ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).comp_fst
      (ν:=μ)
    apply hi.mono'
    · have h1 := hu.aestronglyMeasurable.comp_fst (ν:=μ)
      have h2 : AEStronglyMeasurable (fun z : X × X => z.2) (volume.prod μ) :=
        measurable_snd.aestronglyMeasurable
      exact (h1.inner (𝕜:=ℝ) h2).aemeasurable.pow_const (2:ℕ) |>.aestronglyMeasurable
    have hξ : ∀ᵐ z ∂((volume : Measure X).prod μ), ‖z.2‖ ≤ 1 := Measure.quasiMeasurePreserving_snd.ae h
    filter_upwards [hξ] with z hz
    change ‖⟪u z.1,z.2⟫^2‖ ≤ ‖u z.1‖^2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hz)) _
  exact ⟨hj.integral_prod_left,integral_integral_swap (f:=fun x y => H (x,y)) hj⟩

end NonLocalLib.Application.P19.Horizon
