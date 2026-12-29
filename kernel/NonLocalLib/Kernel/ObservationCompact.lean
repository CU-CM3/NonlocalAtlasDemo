module
public import NonLocalLib.Kernel.TestedCauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong compactness via rank-one observations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}
variable {μ : Measure E} [IsFiniteMeasure μ] {A : E → F} {x : E}
variable {v : ℕ → Lp F 2 (volume.restrict U)} {c : ℝ}

/-- Weighted directional estimates at small macroscopic scales imply
relative compactness in the strong L² topology. Neither a lattice of
horizons nor continuity of the weight is required. -/
theorem Frame.compact (h : Frame μ A) [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hz : ∀ n y, y ∉ U → u n y = 0)
    (hu : ∀ n, Measurable (u n)) (hM : 0 ≤ M) (hb : ∀ n, ∀ᵐ y, ‖u n y‖ ≤ M)

    (hc : 0 < c) (hc' : ∀ y, c * ‖y‖^2 ≤ ∫ ξ, ⟪y,A ξ⟫^2 ∂μ)
    (hs : SmallShifts μ U A u) (he : ∀ n, u n =ᵐ[volume.restrict U] ⇑(v n)) :
    IsCompact (closure (range v)) := by
  have hnorm (n : ℕ) : ‖v n‖ ≤ Real.sqrt ((volume.restrict U).real univ * M^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine (integral_mono_ae (L2.integrable_inner _ _) (integrable_const (M^2)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_of_ae (hb n),he n] with x hn he'
      rw [real_inner_self_eq_norm_sq,← he']
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [integral_const,smul_eq_mul]
  apply compact_of_further
  intro φ hφ
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp F 2 (volume.restrict U)) := inferInstance
  obtain ⟨z,ψ,hψ,_,hw⟩ := NonLocalLib.Kernel.Trajectory.weak_subsequence
    (v ∘ φ) (fun n => hnorm (φ n))
  have ht : Tested U (u ∘ φ ∘ ψ) := tested_of_weak
    (v := v ∘ φ ∘ ψ) (fun n => he _) hw
  exact ⟨ψ,hψ,h.tested_cauchy hU (fun n => hz _) (fun n => hu _) hM
    (fun n => hb _) ht hc hc' (hs.along (hφ.comp hψ).tendsto_atTop) (fun n => he _)⟩

#print axioms Frame.compact

end NonLocalLib.Kernel.Observation
