module
public import NonLocalLib.Kernel.ProbeTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for tests even when a segment crosses the boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
variable {φ : Body d → ℝ} {L : Body d → ℝ}

theorem test_chord_bound (hq : ‖q‖ = 1) (hφ : ContDiff ℝ 1 φ)
    (hb : ∀ x, ‖gradient φ x‖ ≤ M) (he : 0 < ε) (y : Pair d) :
    |chord (transverse d) ε φ y| ≤ M := by
  by_cases h : y.1 = 0
  · have hm := (norm_nonneg _).trans (hb 0)
    simpa [chord,h,transverse] using hm
  have hn : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have h := probe_bound hq hφ hb he (radius_pos y.1) y.2
  simpa only [chord,transverse_increment,probe,direction,radius,ite_eq_right
    (norm_ne_zero_iff.mp hn),mul_smul,smul_inv_smul₀ hn] using h

def insideCost (U : Set (Body d)) (M : ℝ) (y : Pair d) :=
  U.indicator (fun _ => M^2) y.2

theorem test_chord_support {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (P : Projection (Body d) V) {ψ : Body d → V}
    (hs : tsupport ψ ⊆ U) (hb : ∀ y, |chord P ε ψ y| ≤ M) (y : Pair d) :
    (chord P ε ψ y)^2 ≤ insideCost U M y + insideCost U M (step ε y) := by
  have h : (chord P ε ψ y)^2 ≤ M^2 := sq_le_sq.mpr
    ((hb y).trans (le_abs_self _))
  have hn (x) : 0 ≤ U.indicator (fun _ => M^2) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_cases ha : y.2 ∈ U
  · exact h.trans (by rw [insideCost,indicator_of_mem ha]; exact le_add_of_nonneg_right (hn _))
  by_cases hc : y.2+ε • y.1 ∈ U
  · have heq : insideCost U M (step ε y) = M^2 := indicator_of_mem hc _
    rw [heq]
    exact h.trans (le_add_of_nonneg_left (hn _))
  have hz : ψ y.2 = 0 := image_eq_zero_of_notMem_tsupport fun hx => ha (hs hx)
  have hz' : ψ (y.2+ε • y.1) = 0 := image_eq_zero_of_notMem_tsupport fun hx => hc (hs hx)
  simp [chord,hz,hz',insideCost,step,ha,hc]

#print axioms test_chord_bound
#print axioms test_chord_support

end NonLocalLib.Kernel.BondPassage
