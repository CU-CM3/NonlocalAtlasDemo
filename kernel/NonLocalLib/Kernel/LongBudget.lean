module
public import NonLocalLib.Kernel.LongBilinear
public import NonLocalLib.Kernel.ProbeUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform derivative bounds for longitudinal test chords
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {q x ξ : Body d} {U : Set (Body d)} {φ : Body d → Body d}
    {L : Body d → ℝ} {δ : ℕ → ℝ} {μ : Measure (Body d)}
    {G : Body d → Body d →L[ℝ] Body d}
open NonLocalLib.Kernel.Slicing

theorem long_chord_bound (hq : ‖q‖ = 1) (hφ : ContDiff ℝ 1 φ)
    (hb : ∀ x, ‖fderiv ℝ φ x‖ ≤ M) (he : 0 < ε) (y : Pair d) :
    |NonLocalLib.Kernel.BondPassage.chord (longitudinal hq) ε φ y| ≤ M := by
  by_cases h : y.1 = 0
  · have hm := (norm_nonneg _).trans (hb 0)
    simpa [NonLocalLib.Kernel.BondPassage.chord,h] using hm
  rw [long_chord hq ε φ h]
  obtain ⟨t,_,ht⟩ := long_probe_slope hφ he (radius_pos y.1) q y.2
  rw [show longProbe q radius ε φ y = _ from ht]
  exact (long_op _ hq _).trans (hb _)

theorem long_test_budget [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)]
    (hU : MeasurableSet U) (hq : ‖q‖ = 1) (hφ : ContDiff ℝ 1 φ)
    (hs : tsupport φ ⊆ U)
    (hb : ∀ x, ‖fderiv ℝ φ x‖ ≤ M) (he : 0 < ε)
    {F : Pair d → ℝ} (hf : Quadratic (μ.prod volume) F C) (S : Set (Body d)) :
    |∫ y, F y * NonLocalLib.Kernel.BondPassage.chord (longitudinal hq) ε φ y
      ∂μ.prod (volume.restrict S)| ≤
      C + 2 * ∫ y, insideCost U M y ∂μ.prod volume :=
  test_budget (longitudinal hq) hU hs (long_chord_bound hq hφ hb he) hf S

#print axioms long_chord_bound
#print axioms long_test_budget

end NonLocalLib.Kernel.BondPassage
