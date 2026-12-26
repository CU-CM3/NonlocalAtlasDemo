module

public import NonLocalLib.Application.E6ContinueExtend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The homogeneous energy completion in the symmetric jump norm

Finite-energy pressures of L¹ states belong to the closure of gradients
of compact smooth functions. We prove this by orthogonality, applying
the extended test identity to each clipped pressure and passing to the
limit in the pairing. No pressure integrability exponent is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Density

open E6TimePairing E6Conservation E12Energy Module Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c K B : ℝ} {f w : E → ℝ}
    {G H : Energy (jumps μ σ c)}

def core (κ : Measure (E × E)) : Submodule ℝ (Energy κ) :=
  Submodule.span ℝ {P | ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ Lift κ w P}

theorem completion (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) {m : ℝ} (hm : 0 < m)
    {u : E → ℝ} (hu : Integrable u μ) (hp : Power (jumps μ σ c) m u G) :
    G ∈ (core (jumps μ σ c)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro H hH
  have h : SmoothIdentity μ (jumps μ σ c) 0 H := by
    intro w hd hk P hl
    have he := (Submodule.mem_orthogonal' _ _).mp hH P
      (Submodule.subset_span (show ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        Lift (jumps μ σ c) w P from ⟨w,hd,hk,hl⟩))
    simp only [he,E5Tests.dual,Pi.zero_apply,zero_mul,integral_zero]
  choose P hP using fun n => clip_test hp n
  have he (n : ℕ) : ⟪H,P n⟫ = 0 := by
    obtain ⟨B,hB⟩ := (hP n).bound
    let F := fun r : ℝ × ℝ => clip n (pressure m r.1)
    have hF : Continuous F :=
      (((pcontinuous hm).comp continuous_fst).max continuous_const).min continuous_const
    have hz : F (0,0) = 0 := by
      change clip n (pressure m 0) = 0
      rw [pressure_zero,clip_same n (by simp)]
    have h' := extended hσ hc h (integrable_zero _ _ _) (hP n).toLift
      (fun x => (Real.norm_eq_abs _).symm.trans_le (hB x)) hF.continuousAt hz hu hu
      (Eventually.of_forall fun _ => rfl)
    simpa only [E5Tests.dual,Pi.zero_apply,zero_mul,integral_zero] using h'.symm
  apply tendsto_nhds_unique (clip_limit hp H hP)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm)

end Density

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c m : ℝ}

-- claim: E6-t8-3@1
/-- Theorem 8.3 with the completion requirement of Definition 3.1.
The homogeneous norm is expressed using the symmetric form of (1.3).
Taking c equal to half the PV coefficient gives the usual normalization.
The jump formulation does not require the separate Fourier isometry. -/
theorem existence_in_completion (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (f : Lp ℝ 1 μ) (hf : Admissible μ m σ f) :
    ∃ U, Strong μ (jumps μ σ c) m f U ∧
      ∀ t > (0:ℝ≥0), ∃ G, Power (jumps μ σ c) m (U t) G ∧
        G ∈ (Density.core (jumps μ σ c)).topologicalClosure := by
  obtain ⟨U,hU⟩ := existence hσ hc hm f hf
  obtain ⟨G,hG,_⟩ := hU.1.pressure_energy
  refine ⟨U,hU,?_⟩
  intro t ht
  have hp := hG t ht
  rw [Real.toNNReal_coe] at hp
  exact ⟨_,hp,Density.completion hσ hc hm (L1.integrable_coeFn _) hp⟩

#print axioms Density.completion
#print axioms existence_in_completion

end NonLocalLib.Application.E6Continue
