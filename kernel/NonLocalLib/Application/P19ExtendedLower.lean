module

public import NonLocalLib.Kernel.SliceObservationBound
public import NonLocalLib.Application.P19Slicing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Theorem 6.4 with an observation set containing the exterior -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit

open scoped ENNReal

variable {d : ℕ} {U O : Set (Body d)} {q : Body d}
variable {f J : ℝ → ℝ} {a b M K : ℝ} {δ : ℕ → ℝ}
variable {w : Body d → Body d} {z : ℕ → Body d → Body d}

-- claim: P19-t6-4@2
/-- Testing the zero extension on any bounded open observation region
captures boundary jumps. A factor of two allows both orientations
of every crossing bond. This estimate does not identify the sharp
surface coefficient or the full multidimensional strain. -/
theorem extended_lower (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hO : IsOpen O) (hb : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hw₀ : ∀ x ∉ U, w x = 0) (hz₀ : ∀ n, ∀ x ∉ U, z n x = 0)
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M) :
    (longitudinal hq).insideCost (bondMeasure d (normalization d) J) (direction q) O a b w ≤
      2 * liminf (fun n => (longitudinal hq).potential U (normalization d) J f (δ n) (z n)) atTop :=
  (longitudinal hq).observed (longitudinal_even hq) hq (normalization_nonneg d) hK hj hJ
    hc hf ha hr ht hU hO hb hd hdl hw hz hw₀ hz₀ hu hv hM hzM

#print axioms extended_lower
end NonLocalLib.Application.P19Slicing
