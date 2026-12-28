module

public import NonLocalLib.Application.I6FifthPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary distance on a bounded physical base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

def residual (T : Board d h C N ι σ) (x : Plane d) :=
  infDist x (interior (body T))ᶜ

theorem residual_lip (T : Board d h C N ι σ) :
    LipschitzWith 1 (residual T) := lipschitz_infDist_pt _

theorem outside [NeZero d] (T : Board d h C N ι σ) :
    ((interior (body T))ᶜ).Nonempty := by
  by_contra hn
  have hu : body T = univ := eq_univ_of_forall fun x =>
    interior_subset (by_contra fun hx => hn ⟨x,hx⟩)
  obtain ⟨R,hR⟩ := (compact_body T).isBounded.subset_ball (0:Plane d)
  let x : Plane d := WithLp.toLp 2 (fun _ : Fin d => R+1)
  have hx : R < ‖x‖ := by
    apply lt_of_lt_of_le _ (PiLp.norm_apply_le x (0 : Fin d))
    change R < ‖R+1‖
    rw [Real.norm_eq_abs]
    exact (lt_add_one _).trans_le (le_abs_self _)
  have hh : dist x 0 < R := hR (hu.symm ▸ mem_univ x)
  exact not_le.mpr hx (by simpa using hh.le)

theorem near_edge [NeZero d] {x : Plane d} {r : ℝ} (hx : x ∈ body T)
    (hr : 0 < r) (hn : residual T x < r) : ∃ y ∈ frontier (body T), dist x y < r := by
  by_cases hi : x ∈ interior (body T)
  · obtain ⟨z,hz,hz'⟩ := (infDist_lt_iff (outside T)).mp hn
    by_contra h
    have never : ∀ y ∈ ball x r, y ∈ body T → y ∈ interior (body T) := by
      intro y hy hb
      by_contra ho
      exact h ⟨y,⟨subset_closure hb,ho⟩,by rw [dist_comm]; exact hy⟩
    have hb : ball x r ⊆ interior (body T) ∪ (body T)ᶜ := fun y hy =>
      or_iff_not_imp_right.mpr fun hm => never y hy (not_not.mp hm)
    have hz'' : z ∈ ball x r := by rw [mem_ball,dist_comm]; exact hz'
    obtain ⟨_,_,hw,ho⟩ := (convex_ball x r).isPreconnected _ _ isOpen_interior
      (compact_body T).isClosed.isOpen_compl hb ⟨x,mem_ball_self hr,hi⟩
      ⟨z,hz'',fun h => hz (never z hz'' h)⟩
    exact ho (interior_subset hw)
  exact ⟨x,⟨subset_closure hx,hi⟩,by rwa [dist_self]⟩

#print axioms near_edge

end NonLocalLib.Application.I6.Graded.Fifth
