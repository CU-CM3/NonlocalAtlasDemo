module

public import NonLocalLib.Application.E6ContinueRepresentatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Transfer of finite-energy representatives

The orthogonal projection only supplies a bounded linear map on the
ambient space. Every pressure and test to which the inverse identity
is applied is proved to be in the closed smooth subspace.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

def direct (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) : Energy (bond E σ) →L[ℝ] Sobolev E hσ :=
  (bridge E hσ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (JumpSpace E σ).orthogonalProjectionOnto

theorem inverse_direct (hσ : σ ∈ Ioo (0:ℝ) 2) (hp : P ∈ JumpSpace E σ) :
    inverse E hσ (direct E hσ P) = P := by
  change ((bridge E hσ).symm (bridge E hσ
    ((JumpSpace E σ).orthogonalProjectionOnto P))).val = P
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨P,hp⟩ : JumpSpace E σ))

theorem inner_inverse (A B : Sobolev E hσ) :
    ⟪inverse E hσ A,inverse E hσ B⟫ = ⟪A,B⟫ := (bridge E hσ).symm.inner_map_map A B

theorem inner_direct (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hp : P ∈ JumpSpace E σ) (hq : Q ∈ JumpSpace E σ) :
    ⟪direct E hσ P,direct E hσ Q⟫ = ⟪P,Q⟫ := by
  rw [← inner_inverse,inverse_direct hσ hp,inverse_direct hσ hq]

theorem pressure_mem (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hp : Power (bond E σ) m f P) : P ∈ JumpSpace E σ :=
  Density.completion hσ (coefficient_pos hσ) hm (L1.integrable_coeFn _) hp

theorem test_mem (hσ : σ ∈ Ioo (0:ℝ) 2) {φ : ℝ × E → ℝ} (hd : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (t : ℝ) (hp : Lift (bond E σ) (slice φ t) P) :
    P ∈ JumpSpace E σ := by
  have hi : Integrable (slice φ t) volume :=
    (hd.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (E6BoundedTest.slice_support hk t)
  apply Density.completion hσ (coefficient_pos hσ) (show 0 < (1:ℝ) by norm_num) hi
  change Lift (bond E σ) (pressure 1 ∘ slice φ t) P
  rw [show pressure 1 ∘ slice φ t = slice φ t from funext fun _ => E6Mild.identity _]
  exact hp

theorem direct_representative (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hp : P ∈ JumpSpace E σ) (hw : Lift (bond E σ) w P) :
    Represents w (direct E hσ P) := by
  rw [represents_iff,inverse_direct hσ hp]
  exact hw

#print axioms inner_direct
#print axioms direct_representative

end Spectral

end NonLocalLib.Application.E6Continue
