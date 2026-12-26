module

public import NonLocalLib.Application.F4ContinueTests
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, disjoint balls and recovery of a full-volume estimate

Two applications of the same finite selection argument are used below.
The target may be a set of contact slopes rather than a set of points
in the original domain.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

variable {ι : Type*} {x : ι → Space n} {r : ι → ℝ}

/-- A greedy disjoint subfamily, with control of every discarded center. -/
theorem select_balls (s : Finset ι) (h : ∀ i, 0 < r i) :
    ∃ t : Finset ι, t ⊆ s ∧
    (∀ i ∈ t, ∀ j ∈ t, i ≠ j → r i + r j ≤ dist (x i) (x j)) ∧
      ∀ i ∈ s, ∃ j ∈ t, r i ≤ r j ∧ dist (x i) (x j) < 2 * r j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,hm⟩ := s.exists_max_image r hs
      let b := s.filter (fun i => r i + r a ≤ dist (x i) (x a))
      have hb : b ⊆ s := Finset.filter_subset _ _
      have ha' : a ∉ b := by
        simp only [b, Finset.mem_filter, dist_self]
        exact fun h' => (not_le.mpr (add_pos (h a) (h a))) h'.2
      obtain ⟨t,ht,hsep,hcover⟩ := ih b ⟨hb,fun h' => ha' (h' ha)⟩
      have hfar i (hi : i ∈ t) := (Finset.mem_filter.mp (ht hi)).2
      refine ⟨insert a t,Finset.insert_subset ha (ht.trans hb),?_,?_⟩
      · intro i hi j hj hd
        rcases Finset.mem_insert.mp hi with he | hi'
        · subst i
          rcases Finset.mem_insert.mp hj with e | hj'
          · exact (hd e.symm).elim
          · rw [add_comm,dist_comm]
            exact hfar _ hj'
        · rcases Finset.mem_insert.mp hj with e | hj'
          · subst j
            exact hfar _ hi'
          · exact hsep i hi' j hj' hd
      · intro i hi
        by_cases hf : r i + r a ≤ dist (x i) (x a)
        · obtain ⟨j,hj,hj',hd⟩ := hcover i (Finset.mem_filter.mpr ⟨hi,hf⟩)
          exact ⟨j,Finset.mem_insert_of_mem hj,hj',hd⟩
        · exact ⟨a,Finset.mem_insert_self _ _,hm i hi,by linarith [hm i hi]⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅,by simp⟩

def V (n : ℕ) := (volume : Measure (Space n)).real (ball 0 1)

theorem V_pos (n : ℕ) : 0 < V n := by
  exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_ne_top

theorem ball_mass (z : X) {d : ℝ} (hd : 0 < d) :
    volume.real (ball z d) = d ^ n * V n := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hd,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp only [Space,finrank_euclideanSpace_fin,V,measureReal_def]

theorem cover_mass {s E : Set X} (hm : MeasurableSet E) (hf : vol E ≠ ⊤)
    {y : ι → X} {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (hr : ∀ i, 0 < r i)
    (h : ∀ i, c * (r i)^n ≤ volume.real (E ∩ ball (x i) (r i)))
    (t : Finset ι) (hsep : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → r i + r j ≤ dist (x i) (x j))
    (hs : s ⊆ ⋃ i ∈ t, ball (y i) (R*r i)) :
    c * volume.real s ≤ (R^n * V n) * volume.real E := by
  let f i := E ∩ ball (x i) (r i)
  have hd : (↑t : Set ι).PairwiseDisjoint f := by
    intro i hi j hj hn
    apply Set.disjoint_left.mpr
    intro z hi' hj'
    have hi'' := mem_ball.mp hi'.2
    have hj'' := mem_ball.mp hj'.2
    linarith [hsep i hi j hj hn,dist_triangle (x i) z (x j),dist_comm z (x i)]
  have hsum : ∑ i ∈ t, volume.real (f i) ≤ volume.real E := by
    rw [← measureReal_biUnion_finset hd (fun _ _ => hm.inter measurableSet_ball)
      (fun _ _ => measure_ne_top_of_subset inter_subset_left hf)]
    exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_left) hf
  have vv := V_pos n
  have hh := (measureReal_mono (μ := vol) hs (by
    have hfin : (↑t : Set ι).Finite := t.finite_toSet
    finiteness)).trans
    (measureReal_biUnion_finset_le _ _)
  refine (mul_le_mul_of_nonneg_left hh hc.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (show 0 ≤ R^n * V n by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ball_mass _ (mul_pos hR (hr i)),mul_pow]
  change _ ≤ _ * volume.real (E ∩ ball (x i) (r i))
  convert mul_le_mul_of_nonneg_left (h i) (show 0 ≤ R^n * V n by positivity) using 1
  ring

/-- A physical ball contributes mass to E. Nearby physical centers control
how far their images can separate. The target set s is covered by the
uncorrected image balls, which need not be disjoint. -/
theorem family_cover {s E : Set X} (hs : MeasurableSet s) (hm : MeasurableSet E)
    (hf : vol E ≠ ⊤) {y : ι → X} {A D c : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hr : ∀ i, 0 < r i) (h : ∀ i, c * (r i)^n ≤ volume.real (E ∩ ball (x i) (r i)))
    (hd : ∀ i j, r i ≤ r j → dist (x i) (x j) < 2 * r j → dist (y i) (y j) < D*r j)
    (hcov : s ⊆ ⋃ i, ball (y i) (A*r i)) :
    c * volume.real s ≤ ((A+D)^n * V n) * volume.real E := by
  have vv := V_pos n
  by_contra! hh
  have hq : 0 ≤ ((A+D)^n * V n) * volume.real E / c := by positivity
  rw [mul_comm c, ← div_lt_iff₀ hc] at hh
  have h' := ((ENNReal.ofReal_lt_ofReal_iff (hq.trans_lt hh)).mpr hh).trans_le
    (ENNReal.ofReal_toReal_le (a := vol s))
  obtain ⟨K,hK,hcK,hv⟩ := hs.exists_lt_isCompact h'
  obtain ⟨b,hb⟩ := hcK.elim_finite_subcover (fun i => ball (y i) (A*r i))
    (fun _ => isOpen_ball) (hK.trans hcov)
  obtain ⟨t,ht,hsep,hcover⟩ := select_balls (x := x) b hr
  have hK' : K ⊆ ⋃ i ∈ t, ball (y i) ((A+D)*r i) := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hb hz)
    obtain ⟨j,hj,hij,hij'⟩ := hcover i hi
    exact mem_iUnion₂.mpr ⟨j,hj,mem_ball.mpr (by
      linarith [dist_triangle z (y i) (y j), hd i j hij hij',mem_ball.mp hzi,
        mul_le_mul_of_nonneg_left hij hA.le])⟩
  have hmass := cover_mass hm hf (add_pos hA hD) hc hr h t hsep hK'
  have hh' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hcK.measure_lt_top.ne).mpr hv
  rw [ENNReal.toReal_ofReal hq,div_lt_iff₀ hc] at hh'
  rw [mul_comm _ c] at hh'
  exact (not_lt.mpr hmass) hh'

#print axioms family_cover

end NonLocalLib.Application.F4.Weak
