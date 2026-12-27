module

public import NonLocalLib.Application.E1OscDomain
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Distance from the interior ball to the boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T B Ω Ω' : Set E} {o x y : E} {r R d g : ℝ}


def distances (S T : Set E) := {d : ℝ | ∃ x ∈ S, ∃ y ∈ T, dist y x = d}

def clearance (o : E) (R : ℝ) (Ω : Set E) :=
  sInf (distances (ball o R) (frontier Ω))

theorem clear_pos [FiniteDimensional ℝ E] (hΩ : IsOpen Ω) (hproper : Ω ≠ univ)
    (hr : 0 < R) (hi : closedBall o R ⊆ Ω) : 0 < clearance o R Ω := by
  have ho : o ∈ Ω := hi (mem_closedBall_self hr.le)
  have hn : (frontier Ω).Nonempty := Set.ne_empty_iff_nonempty.mp (by
    intro h;exact (frontier_eq_empty_iff.mp h).elim
      (Set.ne_empty_iff_nonempty.mpr ⟨_,ho⟩) hproper)
  obtain ⟨y,hy⟩ := hn
  obtain ⟨d,hd,h₀⟩ := (isCompact_closedBall o R).exists_thickening_subset_open hΩ hi
  apply hd.trans_le
  refine le_csInf ⟨_,o,mem_ball_self hr,y,hy,rfl⟩ ?_
  rintro _ ⟨x,hx,z,hz,rfl⟩
  exact le_of_not_gt (fun hh => (disjoint_frontier_iff_isOpen.mpr hΩ).le_bot
    ⟨hz,h₀ (mem_thickening_iff.mpr ⟨x,ball_subset_closedBall hx,hh⟩)⟩)

theorem inner_ball (hΩ : IsOpen Ω) (hr : 0 < R) (ho : o ∈ Ω)
    (hd : 0 < clearance o R Ω) : ball o (R+clearance o R Ω) ⊆ Ω := by
  let d := clearance o R Ω
  have hin : ball o (R+d) ⊆ (frontier Ω)ᶜ := by
    intro x hx hf
    rw [add_comm,← _root_.thickening_ball hd hr o] at hx
    obtain ⟨y,hy,h⟩ := mem_thickening_iff.mp hx
    apply (not_le.mpr h)
    refine csInf_le ?_ ⟨y,hy,x,hf,rfl⟩
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,rfl⟩
    exact dist_nonneg
  rw [compl_frontier_eq_union_interior,hΩ.interior_eq] at hin
  intro x hx
  by_contra h
  have hc := (convex_ball o (R+d)).isPreconnected Ω (interior Ωᶜ) hΩ isOpen_interior hin
    ⟨o,mem_ball_self (add_pos hr hd),ho⟩ ⟨x,hx,(hin hx).resolve_left h⟩
  obtain ⟨z,_,hz,hz'⟩ := hc
  exact (interior_subset hz') hz

end NonLocalLib.Application.E1.Osc
