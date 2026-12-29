module
public import NonLocalLib.Kernel.SliceWindowLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp comparison on the full zero extension at every bond length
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

/-- The same surrounding-window price controls *every* positive radius.
Use a larger ball to contain bonds of the given length, and identify the
two prices by uniqueness of the limit along a single null sequence. -/
theorem Projection.whole_upper
    (hq : ‖q‖ = 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hi : closure U ⊆ O) (h₀ : ∀ x ∉ U, w x = 0) (he : 0 < ε) :
    P.potential univ C J f ε w ≤
      P.insideCost (bondMeasure d C J) (direction q) O a b w := by
  obtain ⟨R,hR⟩ := hb.closure.exists_norm_le
  let D : Set (Body d) := ball 0 (R+(ε+1))
  have hD : IsOpen D := isOpen_ball
  have hB' : Bornology.IsBounded D := Metric.isBounded_ball
  have hsub : closure U ⊆ D := fun x hx =>
    mem_ball_zero_iff.mpr ((hR x hx).trans_lt (lt_add_of_pos_right _ (by positivity)))
  have hmD : MemLp w 2 (volume.restrict D) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((zero_norm_le hU.measurableSet h₀ D).trans_lt hu.eLpNorm_lt_top)
  have hcl : Clearance D w (ε+1) := by
    intro x hx y hy
    have hx' : x ∈ U := by_contra fun h => hx (h₀ _ h)
    have h := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at h
    exact mem_ball_zero_iff.mpr (h.trans_lt
      ((add_lt_add_of_lt_of_le (mem_ball.mp hy) (hR _ (subset_closure hx'))).trans_eq (add_comm _ _)))
  let t : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have ht' : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have heq {O' : Set (Body d)} := P.whole_limit (O := O') hq hC hK hj hJ hc hf ha hr ht hU hb
    (fun n => show 0 < t n by unfold t; positivity) ht' hw hu hM hm
  rw [tendsto_nhds_unique (heq hO hB hi h₀) (heq hD hB' hsub h₀)]
  have h := P.contained (extended hc hf ha hr ht).origin hD hcl he (lt_add_one _) C J
  rw [P.potential_extend he,P.potential_extend he] at h
  rw [h]
  exact P.clear_upper hq hC hK hj hJ hc hf ha hr ht hD hB' hw hmD hcl he (lt_add_one _)

#print axioms Projection.whole_upper

end NonLocalLib.Kernel.SliceLimit
