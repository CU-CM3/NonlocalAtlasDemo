module
public import NonLocalLib.Kernel.ShortLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the two-endpoint limit to the total energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)
variable [BorelSpace V] [SecondCountableTopology V]

theorem Projection.window_short (hs : P.reversible)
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
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hconv : Convex ℝ O) (hsc : shortChords U)
    (h₀ : ∀ x ∉ U, w x = 0) :
    Tendsto (fun n => P.potential U C J f (δ n) w) atTop
      (𝓝 ((P.insideCost (bondMeasure d C J) (direction q) O a b w +
        P.insideCost (bondMeasure d C J) (direction q) U a b w) / 2)) := by
  rcases eq_or_lt_of_le (show P.insideCost (bondMeasure d C J) (direction q) O a b w ≤ ∞ from le_top) with hfin|hfin
  · refine tendsto_of_le_liminf_of_limsup_le
      (P.window_lower hs hq hC hK hj hJ hn hc hf ha hr ht hU hb hd hdl hw hu hM hm hO hB h₀
        (fun _ => hw) (by simp) (fun _ => h₀)) ?_
    simp [hfin,ENNReal.top_div_of_ne_top]
  have he := P.whole_limit hq hC hK hj hJ hc hf ha hr ht hU hb hd hdl hw hu hM hm hO hB hi h₀
  have hp := P.short_limit hq hC hK hj hJ hn hc hf ha hr ht hU hb hd hdl hw hu hM hm hO hB hi hconv hsc hfin
  refine (ENNReal.Tendsto.div_const (b := 2) (he.add hp) (Or.inr (by norm_num))).congr' ?_
  filter_upwards with n
  have H := extended hc hf ha hr ht
  rw [P.physical_count hs H.measurable H.origin hj hw hU.measurableSet h₀ (hd n)]
  rw [ENNReal.div_eq_inv_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul]

#print axioms Projection.window_short

end NonLocalLib.Kernel.SliceLimit
