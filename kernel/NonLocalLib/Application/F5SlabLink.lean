module

public import NonLocalLib.Application.F5SlabMiddle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, existence of a nearby intermediate interface point
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K G I : Set (Space n)}
open NonLocalLib.Application.F5Density (Boundary)

theorem mid_limit (n : ℕ) [NeZero n] :
    ∃ d > (0:ℝ), ∀ ⦃b : OrthonormalBasis (Fin n) ℝ (Space n)⦄ ⦃E : Set (Space n)⦄
      ⦃x e : Space n⦄ ⦃ε : ℝ⦄,
      Approx b (ball 0 1) E → MeasurableSet E → Boundary 0 E → ‖e‖ = 1 →
      UnitBand E e ε → ε ≤ d → ‖x‖ ≤ 51/100 → x ∈ frontier E →
      ∃ z ∈ frontier E, dist z x ≤ 27/100 ∧ ‖z‖ ≤ 27/100 := by
  obtain ⟨L,hL,hb⟩ := slope_bound
  obtain ⟨δ,hd,hh⟩ := thin_choice n one_pos hL one_pos
  refine ⟨min (δ/2) (1/1000),lt_min (half_pos hd.1) (by norm_num),?_⟩
  intro b E x e ε m he hx hu h hε hz hz'
  have hε₀ := (le_min_iff.mp hε).2
  have hε₁ := (le_min_iff.mp hε).1
  have hε' := h.nn (boundary_frontier hx)
  have hr : (0:ℝ) < 3/4 := by norm_num
  have ho : closedBall (0:Space n) (3/4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hf : Flat E 0 e (3/4) (2*ε) := by
    intro y hy h'
    rw [height,sub_zero]
    exact (h _ (ho hy) h').trans (by linarith)
  have h₁ : volume.real (belt 0 e (3/4) (2*ε)) < lowerVolume n L * (3/4)^n := by
    have hs : belt 0 e (3/4) (2*ε) ⊆ belt 0 e (3/4) δ := by
      intro y hy
      exact ⟨hy.1,(show |height 0 e y| ≤ 2*ε*(3/4) from hy.2).trans
        (show 2*ε*(3/4) ≤ δ*(3/4) by linarith)⟩
    exact (measureReal_mono hs (belt_fin _ _ _ _)).trans_lt (hh _ _ hu _ hr).1
  rcases top_choice hf with ht|ht
  · exact middle_point hu h hz hz' hε₀ ht (low_of_mass hf ht
      (h₁.trans_le (m.phase_volume he hL hb hr ho hx)))
  have hl := low_of_mass hf.compl ht (h₁.trans_le
    ((m.reverse he).phase_volume he.compl hL hb hr ho (complement_boundary hx)))
  simpa only [frontier_compl] using middle_point hu h.compl hz
    (by rwa [frontier_compl]) hε₀ ht hl

#print axioms mid_limit

end NonLocalLib.Application.F5.ClassicalArea
