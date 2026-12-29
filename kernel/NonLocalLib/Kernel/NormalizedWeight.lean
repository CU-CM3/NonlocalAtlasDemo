module
public import NonLocalLib.Kernel.BondCosine
public import NonLocalLib.Kernel.SliceAngularField
public import NonLocalLib.Kernel.FourthMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalizing a bounded radial weight for the fourth moment formula
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

open NonLocalLib.Kernel.Isotropic

def radialProfile (d : ℕ) (W : ℝ → ℝ) (r : ℝ) := quotient W r / (omega d * radialMass d W)

theorem weight_norm (hj : Measurable W) (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ W r)
    (hW : ∀ r ∈ Ico (0:ℝ) 1, W r ≤ K) :
    Integrable (fun z : Body d => quotient W ‖z‖ * ‖z‖ ^ 2) volume := by
  let B := stdOrthonormalBasis ℝ (Body d)
  have hK := (hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)
  have hi := quotient_integrable (d:=d) hj hK
    (fun r hr => by rw [abs_of_nonneg (hp r hr)]; exact hW r hr)
  have hh := integrable_finsetSum Finset.univ fun i _ => hi (B i)
  simpa only [← Finset.mul_sum,B.sum_sq_inner_right] using hh

theorem normalize_weight [NeZero d] (hj : Measurable W) (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ W r)
    (hW : ∀ r ∈ Ico (0:ℝ) 1, W r ≤ K) (hr : 0 < radialMass d W) :
    Profile (Body d) (radialProfile d W) := by
  have h := omega_pos d
  have he : ∀ z : Body d, radialProfile d W ‖z‖ * ‖z‖^2 =
      (quotient W ‖z‖ * ‖z‖^2) / (omega d * radialMass d W) := by
    intro z
    rw [radialProfile,div_mul_eq_mul_div]
  refine ⟨(quotient_meas hj).div measurable_const,?_,?_,?_,?_⟩
  · intro r h0
    refine div_nonneg ?_ (by positivity)
    unfold quotient
    split
    · exact div_nonneg (hp r ⟨h0,by assumption⟩) h0
    exact le_rfl
  · intro r h1
    simp [radialProfile,quotient,h1.not_gt]
  · simp_rw [he]
    exact (weight_norm hj hp hW).div_const _
  simp_rw [he]
  rw [integral_div,quotient_trace,finrank_euclideanSpace_fin,
    omega_eq (finrank_euclideanSpace_fin ..)]
  field_simp

#print axioms weight_norm
#print axioms normalize_weight

end NonLocalLib.Kernel.Slicing
