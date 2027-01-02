module

public import NonLocalLib.Application.A7Frozen
public import NonLocalLib.Application.A7FifthFractional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A7 · Complete comparison criterion for a logarithmic expansion

The coefficient is forced to be nonnegative. A coefficient of zero
makes the comparison solution stationary. The critical amplification
then detects every nonzero datum.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

theorem stationary_solution {u : State X} (hi : Integrable (wave u)) :
    solution u 2 (0/2) (density (heat 2 (logHeat 0)) (wave u)) := by
  refine ⟨initial_heat _ _ hi,fun t ht => ?_⟩
  have hf := profile_integrable
    (show Measurable (heat (X:=X) 2 (logHeat 0)) by unfold heat; fun_prop)
    (fun _ => by simp [heat,logHeat,coefficientInCycles]) hi ht
  exact ⟨L1Inversion.inverse_continuous hf,real_heat _ _ _ _,_,hf,rfl,transformed_heat hf,
    heat_angular u 2 (0/2) t⟩

theorem null_amplitude (J : X → ℝ) (c : ℝ) (t : ℝ) :
    amplified J c 0 t = 0 := by
  have h0 : wave (0 : State X) = 0 := by
    funext ξ
    exact norm_le_zero_iff.mp (by simpa only [norm_zero] using wave_bound (0 : State X) ξ)
  have hp (p : X → ℝ) (s : ℝ) : density p (wave (0:State X)) s = 0 := by
    have hf : profile p (wave (0 : State X)) s = 0 := by
      funext ξ
      simp [profile,h0]
    rw [density,hf]
    funext x
    simp [Real.fourierInv_eq]
  simp [amplified,discrepancy,hp]

-- claim: A7-t5-1@2
/-- Theorem 5.1, pp. 289–290. For the literal quotient expansion the
scaled uniform comparison holds exactly for positive coefficient or zero
datum. The inverse transforms give the actual jump and heat solutions. -/
theorem clock_criterion [Nontrivial X] (h : Law J) {c : ℝ} (g : logExpansion J c)
    {u : State X} (hu : Integrable (angular (⇑u))) :
    0 ≤ c ∧
    (∀ t, 0 ≤ t → Continuous (density (loss J) (wave u) t) ∧
      density (loss J) (wave u) t =ᵐ[volume] complexify (⇑(evolve (rate h.integrable) u t))) ∧
    solution u 2 (c/2) (density (heat 2 (logHeat c)) (wave u)) ∧
    (Tendsto (amplified J c u) atTop (𝓝 0) ↔ 0 < c ∨ u = 0) ∧
    (c = 0 → u ≠ 0 → Tendsto (amplified J c u) atTop atTop) := by
  have hi := integrable_cycles hu
  have hc := log_nonnegative h g
  refine ⟨hc,fun _ ht => ⟨L1Inversion.inverse_continuous
    (profile_integrable h.continuous.measurable h.loss_nonneg hi ht),jump_ae h ht hi⟩,?_,?_,?_⟩
  · rcases hc.eq_or_lt with rfl|hp
    · exact stationary_solution hi
    exact heat_solution 2 (half_pos hp) hi
  · constructor
    · intro ht
      by_cases hp : 0 < c
      · exact Or.inl hp
      have he := le_antisymm (le_of_not_gt hp) hc
      subst c
      exact Or.inr (by
        by_contra hn
        obtain ⟨_,hlt,hge⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
          ((diverges h hi hn).eventually (eventually_ge_atTop 1))).exists
        exact hlt.not_ge hge)
    rintro (hp|rfl)
    · unfold amplified discrepancy
      simp_rw [heat_clock]
      exact log_decay h hp g hi
    exact (tendsto_const_nhds (x:=(0:ℝ))).congr fun t => (null_amplitude J c t).symm
  rintro rfl hn
  exact diverges h hi hn

#print axioms clock_criterion

end NonLocalLib.Application.A7.Fifth
