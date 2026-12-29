module
public import NonLocalLib.Application.P19ConvexLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior orientations and zero-extended fields on a larger window
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit
open scoped ENNReal
open NonLocalLib.Application.P19

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {f J : ℝ → ℝ} {a b M K ε : ℝ} {δ : ℕ → ℝ}
variable {x : SliceField U (Body d)} {w : Body d → Body d}

variable (L : Material J f K a b) (hq : ‖q‖ = 1)
include L hq

def exteriorPrice (hq : ‖q‖ = 1) (J f : ℝ → ℝ) (ε : ℝ)
    (x : SliceField U (Body d)) :=
  (longitudinal hq).potential univ (normalization d) J f ε (zeroOutside x)

-- claim: P19-t6-5@1
/-- Start on the whole zero-extended body, or only at points in U.
The exact finite-horizon identity counts both orientations in the
first term and only interior pairs in the second term. -/
theorem exact_count (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (he : 0 < ε) (u : SliceField U (Body d)) :
    exteriorPrice hq J f ε u +
      (longitudinal hq).paired U (normalization d) J f ε (zeroOutside u) =
      2 * ENNReal.ofReal (Horizon.PD ε J f u) := by
  rw [physical_slice L hq hU hb he]
  exact (longitudinal hq).physical_count (longitudinal_even hq)
    L.profile.measurable L.profile.origin L.meas (zero_meas hU _) hU.measurableSet
    (fun _ ht => indicator_of_notMem ht _) he _

theorem outer_limit
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    (hi : closure U ⊆ O) :
    Tendsto (fun n => exteriorPrice hq J f (δ n) x) atTop (𝓝 (price hq O J a b w)) := by
  refine ((longitudinal hq).whole_limit
    hq (normalization_nonneg d) L.cap L.meas L.bound L.concave L.continuous L.initial L.start L.stop hU hb hd hdl hw.1 hw.mem hM hw.2.2.1 hO hB hi hw.2.1).congr' ?_
  exact Eventually.of_forall fun n =>
    hw.cost (longitudinal hq) hU L.meas L.profile.measurable (hd n) _ _

theorem outer_lower
    (hU : IsOpen U) (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    {y : ℕ → SliceField U (Body d)} (hy : Tendsto y atTop (𝓝 x)) :
    price hq O J a b w ≤ liminf (fun n => exteriorPrice hq J f (δ n) (y n)) atTop := by
  have hmo : MemLp w 2 (volume.restrict O) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((zero_norm_le hU.measurableSet hw.2.1 O).trans_lt hw.mem.eLpNorm_lt_top)
  have hl := (longitudinal hq).core_lower
    hq (normalization_nonneg d) L.cap L.meas L.bound L.nonneg L.concave L.continuous L.initial L.start L.stop hO hB hd hdl hw.1 hmo hM hw.2.2.1
    (fun n => zero_meas hU (y n)) (zero_limit_on hU.measurableSet hw.2.1
      (fun _ _ ht => indicator_of_notMem ht _) (hw.strong hU hy) O)
  refine hl.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  have h := (longitudinal hq).paired_le_all L.meas L.profile.measurable
    (zero_meas hU (y n)) O (δ n) (normalization d)
  rw [Projection.paired_extend _ (hd n),Projection.potential_extend _ (hd n)] at h
  exact h

#print axioms exact_count
#print axioms outer_limit
#print axioms outer_lower

end NonLocalLib.Application.P19Slicing
