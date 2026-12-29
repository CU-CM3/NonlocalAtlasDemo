module
public import NonLocalLib.Application.P18GradientBudget
public import NonLocalLib.Application.P18Slicing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The spatial energy bound with the SBV input separated
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
open NonLocalLib.Kernel.SliceLimit (Body jumps direction dir_unit transverse)
variable {q e : Body 2} {K a β : ℝ} {W : ℝ → ℝ} {c : ℝ≥0∞}
variable {D J : Set (Body 2)} {u : Body 2 → ℝ}
open NonLocalLib.Application.P18Slicing NonLocalLib.Kernel.SliceLimit
variable {U : Set (Body 2)} {f : ℝ → ℝ} {δ : ℕ → ℝ} {M : ℝ}
variable {w : Body 2 → ℝ} {z : ℕ → Body 2 → ℝ}

-- claim: P18-t3-1@2
/-- Estimate for the full left side of (3.2) at a fixed time, given the
SBV representation of the limit. No a priori bound on the L² norm of
its gradient or on its crack length. Uniform time compactness and
identification of the SBV structure are separate steps. -/
theorem sbv_bound (s : Variation U J w) (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable W) (hJ : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 β))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t) :
    fractureCost s a β W ≤ ENNReal.ofReal (Real.pi/2) *
      liminf (fun n => (transverse 2).potential U 1 W f (δ n) (z n)) atTop := by
  by_cases hL : liminf (fun n => (transverse 2).potential U 1 W f (δ n) (z n)) atTop < ∞
  · obtain ⟨hs,hupp⟩ := integrated_lines hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv
        hM hzM hL
    exact gradient_surface s hq hj hp hJ ha.le (extended hc hf ha hr ht).cap.le
        (hs.mono fun _ h => h.1) hupp
  rw [not_lt_top_iff.mp hL]
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  exact le_top

#print axioms sbv_bound

end NonLocalLib.Application.P18.ScalarSections
