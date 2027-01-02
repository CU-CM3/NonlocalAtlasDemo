module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierCharts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · compactness of the closure makes the radius ratio uniform
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {Ω : Set (Vec d)} {M a : ℝ} {μ : Measure (Vec d)}

theorem interior (ho : IsOpen Ω) (hx : o ∈ Ω) :
    ∃ r > 0, ∃ κ > 0, Piece Ω (ball o r) κ := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho o hx
  refine ⟨r/2,by positivity,min r (1/4),by positivity,?_⟩
  intro h hh hh' x hx₀ _
  refine ⟨x,?_⟩
  intro y hy
  have hy₁ := mem_ball.mp hy
  have he := mul_le_mul_of_nonneg_right (min_le_left r (1/4)) hh.le
  have he' := mul_le_mul_of_nonneg_right (min_le_right r (1/4)) hh.le
  refine ⟨hs (mem_ball.mpr ?_),mem_ball.mpr (by linarith)⟩
  linarith only [he,hy₁,mem_ball.mp hx₀,dist_triangle y x o,mul_le_of_le_one_right hr.le hh']

theorem piece_union {S T : Set (Vec d)} {κ τ : ℝ} (hs : Piece Ω S κ) (ht : Piece Ω T τ) :
    Piece Ω (S ∪ T) (min κ τ) := by
  intro h hh hh' x hx hx'
  rcases hx with hx|hx
  · obtain ⟨y,hy⟩ := hs h hh hh' x hx hx'
    refine ⟨y,(ball_subset_ball ?_).trans hy⟩
    linarith only [mul_le_mul_of_nonneg_right (min_le_left κ τ) hh.le]
  · obtain ⟨y,hy⟩ := ht h hh hh' x hx hx'
    refine ⟨y,(ball_subset_ball ?_).trans hy⟩
    linarith only [mul_le_mul_of_nonneg_right (min_le_right κ τ) hh.le]

theorem uniform (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hl : LipschitzBoundary Ω) :
    ∃ κ > 0, InteriorBalls Ω κ := by
  have he : ∃ κ > 0, Piece Ω (closure Ω) κ := by
    refine hb.isCompact_closure.induction_on (p := fun S => ∃ κ > 0, Piece Ω S κ) ?_ ?_ ?_ ?_
    · exact ⟨1,zero_lt_one,by simp [Piece]⟩
    · rintro S T hst ⟨κ,hκ,hs⟩
      exact ⟨κ,hκ,fun h hh hh' x hx => hs h hh hh' x (hst hx)⟩
    · rintro S T ⟨κ,hκ,hs⟩ ⟨τ,hτ,ht⟩
      exact ⟨_,lt_min hκ hτ,piece_union hs ht⟩
    · intro x hx
      obtain ⟨r,hr,hκ⟩ : ∃ r > 0, ∃ κ > 0, Piece Ω (ball x r) κ := by
        by_cases h : x ∈ Ω
        · exact interior ho h
        · exact local_chart hl (by rw [ho.frontier_eq]; exact ⟨hx,h⟩)
      exact ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),hκ⟩
  obtain ⟨κ,hκ,hs⟩ := he
  exact ⟨κ,hκ,fun h hh hh' x hx => hs h hh hh' x (subset_closure hx) hx⟩

end NonLocalLib.Application.G8.PowerBarrier
