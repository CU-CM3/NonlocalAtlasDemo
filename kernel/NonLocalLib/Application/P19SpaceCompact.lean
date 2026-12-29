module
public import NonLocalLib.Application.P19MacroBonds
public import NonLocalLib.Kernel.ChainedScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Spatial compactness for arbitrary vanishing horizons
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel NonLocalLib.Kernel.Observation
open scoped Classical
variable {n : ℕ} {R δ t K a β : ℝ}
local notation "X" => Space n
variable {D : Set (Space n)} {u : Space n → Space n} {J f : ℝ → ℝ}
variable {μ : Measure (Space n)} [IsFiniteMeasure μ] {m : ℕ}

/-- Compactness uses the physical one-sided energy. Only positivity of the
total influence is needed for the directional frame. No fixed ratio of
neighbouring horizons or a priori compactness assumption is imposed. -/
theorem physical_compact [NeZero n] [IsFiniteMeasure (volume.restrict D)]
    (hD : MeasurableSet D) (hf : Cohesive f) (hJ : Influence n J)
    (hi : 0 < SliceLimit.ballInfluence n J)
    {s : ℕ → ℝ} {v : ℕ → Field D} {C : ℝ}
    (hd : ∀ i, 0 < s i) (hl : Tendsto s atTop (𝓝 0)) (hC : 0 < C)
    (he : ∀ i, PD (s i) J f (v i) ≤ C) (hr : 0 ≤ R)
    (hb : ∀ i, ∀ᵐ y ∂volume.restrict D, ‖v i y‖ ≤ R) :
    IsCompact (closure (range v)) := by
  have := finite_bonds hJ
  obtain ⟨c,hc,h⟩ := radial_covariance hJ hi
  have hu (i) : ∀ᵐ x, ‖extension (v i) x‖ ≤ R := by
    filter_upwards [(ae_restrict_iff' hD).mp (hb i)] with x hx
    by_cases h : x ∈ D
    · rw [extension,indicator_of_mem h]
      exact hx h
    rw [ext_zero _ x h,norm_zero]
    exact hr
  refine (radial_frame n J).compact hD (fun i => ext_zero (v i))
    (fun i => ext_meas hD (v i)) hr hu hc h ?_ ?_
  · have hw := omega_pos n
    have hp := hf.positive 1 one_pos
    let L := (1+4*R^2) / f 1 * (2 * omega n * C)
    apply SmallShifts.of_chain hd hl (show 0 < L by unfold L; positivity)
    intro i m hm hs
    refine (macro_increment hD (hd i) hf hJ hm hs (v i) (hu i)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (he i) (by positivity)) (by positivity))
      (mul_pos (Nat.cast_pos.mpr hm) (hd i)).le
  intro i
  filter_upwards [ae_restrict_mem hD] with x hx
  exact indicator_of_mem hx _

#print axioms physical_compact

end NonLocalLib.Application.P19.Horizon
