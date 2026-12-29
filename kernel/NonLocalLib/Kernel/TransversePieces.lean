module
public import NonLocalLib.Kernel.TransverseGraph
public import NonLocalLib.Kernel.SecantTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable inverse-Lipschitz pieces from pointwise tangency alone
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

open TopologicalSpace
theorem local_inverse (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (ht : ⟪n,e⟫ ≠ 0) (hf : flatAt J x n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ, 0 < L ∧ ∀ y ∈ J, dist y x < ρ →
      dist y x ≤ L * dist (screenMap e y) (screenMap e x) := by
  obtain ⟨ρ,hρ,hp⟩ := hf ((1-1/2) * |⟪n,e⟫|) (by
    apply mul_pos (by norm_num) (abs_pos.mpr ht))
  refine ⟨ρ,hρ,2*(1+1/|⟪n,e⟫|),by positivity,fun y hy hd => ?_⟩
  have hg := hp y hy hd
  have hT : narrow {y,x} n e 2 := by
    intro a ha b hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · simp
    · rw [show b = x from hb]; exact hg
    · have ha' : a = x := ha
      subst a
      rw [← neg_sub b x,inner_neg_right,abs_neg,dist_comm x b]
      exact hg
    · have ha' : a = x := ha
      have hb' : b = x := hb
      simp [ha',hb']
  refine (length_control he ht one_lt_two hT (by simp : y ∈ ({y,x} : Set E)) (by simp : x ∈
    ({y,x} : Set E))).2.trans ?_
  have hline (u : E) : hit e n 0 u = hit e n 0 (screenMap e u).val := by
    obtain ⟨⟨t,z⟩,rfl⟩ := (frame he).surjective u
    rw [frame_apply,screen_point,hit_line ht]
  rw [hline y,hline x,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hit_distance he hn _ _) (by norm_num)

abbrev InverseIndex := ℚ × ℕ × ℕ
def inversePiece (J : Set E) (e : E) (i : InverseIndex) : Set E :=
  {x ∈ J | 0 < i.2.2 ∧ dist x (denseSeq E i.2.1) < (i.1:ℝ)/2 ∧
    ∀ y ∈ J, dist y x < (i.1:ℝ) → dist y x ≤
      (i.2.2:ℝ) * dist (screenMap e y) (screenMap e x)}

theorem on_piece (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (ht : ⟪n,e⟫ ≠ 0) (hf : flatAt J x n) (hx : x ∈ J) :
    ∃ i, x ∈ inversePiece J e i := by
  obtain ⟨ρ,hρ,L,hL,hi⟩ := local_inverse he hn ht hf
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hρ
  obtain ⟨a,ha⟩ := (denseRange_denseSeq E).exists_dist_lt x (half_pos hq)
  obtain ⟨m,hm⟩ := exists_nat_gt L
  exact ⟨(q,a,m),hx,by exact_mod_cast hL.trans hm,ha,fun y hy hd =>
    (hi y hy (hd.trans hq')).trans (mul_le_mul_of_nonneg_right hm.le dist_nonneg)⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem inverse_control (J : Set E) (e : E) (i : InverseIndex) :
    graphControl (inversePiece J e i) e ((i.2.2:ℝ)+1) := by
  intro z y t u hx hy
  have hd : dist (point e y u) (point e z t) < (i.1:ℝ) :=
    (dist_triangle_right _ _ (denseSeq E i.2.1)).trans_lt
      ((add_lt_add hy.2.2.1 hx.2.2.1).trans_eq (by ring))
  have h := hx.2.2.2 _ hy.1 hd
  rw [screen_point,screen_point] at h
  exact h.trans (by gcongr; linarith)

#print axioms local_inverse
#print axioms on_piece
#print axioms inverse_control

end NonLocalLib.Kernel.Slicing
