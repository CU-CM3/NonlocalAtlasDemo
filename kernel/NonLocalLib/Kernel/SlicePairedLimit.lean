module
public import NonLocalLib.Kernel.SliceBothSides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong lower estimate and exact limit for the two-endpoint restriction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
variable {w : Body d → V} {z : ℕ → Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

variable [BorelSpace V] [SecondCountableTopology V]

theorem Projection.core_lower
    (hq : ‖q‖ = 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hz : ∀ n, Measurable (z n))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0)) :
    P.insideCost (bondMeasure d C J) (direction q) U a b w ≤
      liminf (fun n => P.paired U C J f (δ n) (z n)) atTop := by
  have h := P.paired_lower (extended hc hf ha hr ht) hq hC hK hj hJ hn hU hb hd hdl
    hw hz hu hv hM hm
  simpa only [P.paired_extend (hd _)] using h

theorem Projection.core_limit
    (hq : ‖q‖ = 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hconv : Convex ℝ U) :
    Tendsto (fun n => P.paired U C J f (δ n) w) atTop
      (𝓝 (P.insideCost (bondMeasure d C J) (direction q) U a b w)) := by
  refine tendsto_of_le_liminf_of_limsup_le
    (P.core_lower hq hC hK hj hJ hn hc hf ha hr ht hU hb hd hdl hw hu hM hm (fun _ => hw) (by simp)) ?_
  refine limsup_le_of_le (h := Eventually.of_forall fun n => ?_)
  have h := P.paired_upper (extended hc hf ha hr ht) (tangential_limit hc hf ha hr ht)
    hq hU hb hconv hC hK hj hJ hw hu (hd n)
  rwa [P.paired_extend (hd n)] at h

theorem Projection.two_windows (hs : P.reversible)
    (hq : ‖q‖ = 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (h₀ : ∀ x ∉ U, w x = 0)
    (hz : ∀ n, Measurable (z n))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hz₀ : ∀ n, ∀ x ∉ U, z n x = 0) :
    P.insideCost (bondMeasure d C J) (direction q) O a b w +
      P.insideCost (bondMeasure d C J) (direction q) U a b w ≤
      2 * liminf (fun n => P.potential U C J f (δ n) (z n)) atTop := by
  have hmo : MemLp w 2 (volume.restrict O) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((zero_norm_le hU.measurableSet h₀ O).trans_lt hu.eLpNorm_lt_top)
  have ho := P.core_lower hq hC hK hj hJ hn hc hf ha hr ht hO hB hd hdl hw hmo hM hm hz
    (zero_limit_on hU.measurableSet h₀ hz₀ hv O)
  have hi := P.core_lower hq hC hK hj hJ hn hc hf ha hr ht hU hb hd hdl hw hu hM hm hz hv
  refine ((add_le_add ho hi).trans (ENNReal.le_liminf_add _ _)).trans (twice_lower ?_)
  intro n
  have H := extended hc hf ha hr ht
  have ht' := P.paired_le_all hj H.measurable (hz n) O (δ n) C
  rw [P.paired_extend (hd n),P.potential_extend (hd n)] at ht'
  exact (add_le_add_left ht' _).trans_eq
    (P.physical_count hs H.measurable H.origin hj (hz n) hU.measurableSet (hz₀ n) (hd n) C)

#print axioms Projection.core_lower
#print axioms Projection.core_limit
#print axioms Projection.two_windows

end NonLocalLib.Kernel.SliceLimit
