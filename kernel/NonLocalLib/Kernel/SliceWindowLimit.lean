module
public import NonLocalLib.Kernel.SlicePairedLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact window formula for a reversible energy with a fixed exterior value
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

theorem Projection.whole_limit
    (hq : ‖q‖ = 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hi : closure U ⊆ O) (h₀ : ∀ x ∉ U, w x = 0) :
    Tendsto (fun n => P.potential univ C J f (δ n) w) atTop
      (𝓝 (P.insideCost (bondMeasure d C J) (direction q) O a b w)) := by
  have h₁ : ∀ x ∉ closure U, w x = 0 := fun x hx => h₀ x (fun hu' => hx (subset_closure hu'))
  have hmo : MemLp w 2 (volume.restrict O) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((zero_norm_le hU.measurableSet h₀ O).trans_lt hu.eLpNorm_lt_top)
  obtain ⟨ρ,hρ,hc'⟩ := clearance_of_compact hO hb.isCompact_closure hi h₁
  refine (P.fixed_interior hq hC hK hj hJ hc hf ha hr ht hO hB hd hdl hw hmo hM
    (Eventually.of_forall hm) hb.isCompact_closure hi h₁).congr' ?_
  filter_upwards [hdl.eventually (gt_mem_nhds hρ)] with n hn
  have h := (extended hc hf ha hr ht).origin
  have he := P.contained h hO hc' (hd n) hn C J
  rw [P.potential_extend (hd n),P.potential_extend (hd n)] at he
  exact he.symm

theorem Projection.window_limit (hs : P.reversible)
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
    (hi : closure U ⊆ O) (h₀ : ∀ x ∉ U, w x = 0) (hconv : Convex ℝ U) :
    Tendsto (fun n => P.potential U C J f (δ n) w) atTop
      (𝓝 ((P.insideCost (bondMeasure d C J) (direction q) O a b w +
        P.insideCost (bondMeasure d C J) (direction q) U a b w) / 2)) := by
  have he := P.whole_limit hq hC hK hj hJ hc hf ha hr ht hU hb hd hdl hw hu hM hm hO hB hi h₀
  have hp := P.core_limit hq hC hK hj hJ hn hc hf ha hr ht hU hb hd hdl hw hu hM hm hconv
  refine (ENNReal.Tendsto.div_const (b := 2) (he.add hp) (Or.inr (by norm_num))).congr' ?_
  filter_upwards with n
  have H := extended hc hf ha hr ht
  rw [P.physical_count hs H.measurable H.origin hj hw hU.measurableSet h₀ (hd n)]
  rw [ENNReal.div_eq_inv_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul]

theorem Projection.window_lower (hs : P.reversible)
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
    (P.insideCost (bondMeasure d C J) (direction q) O a b w +
        P.insideCost (bondMeasure d C J) (direction q) U a b w) / 2 ≤
      liminf (fun n => P.potential U C J f (δ n) (z n)) atTop := by
  rw [ENNReal.div_le_iff_le_mul (.inl (by norm_num)) (.inl (by simp)),mul_comm]
  exact P.two_windows hs hq hC hK hj hJ hn hc hf ha hr ht hU hb hd hdl hw hu hM hm hO hB h₀ hz hv hz₀

#print axioms Projection.whole_limit
#print axioms Projection.window_limit
#print axioms Projection.window_lower

end NonLocalLib.Kernel.SliceLimit
