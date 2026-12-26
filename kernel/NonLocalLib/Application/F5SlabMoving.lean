module

public import NonLocalLib.Application.F5SlabThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, continuity of weighted area under translation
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

theorem radial_shift (hM : 0 < M) (hb : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M)
    (x z y : X) (hr : 0 < r) : |radial z r y - radial x r y| ≤ 2*M/r * dist z x := by
  let w := y-z+x
  have he : radial z r y = radial x r w := by simp [radial,rarg,w]
  have hh := (show Convex ℝ (univ : Set X) from convex_univ).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => (radial_weight x hr).smooth.differentiable one_ne_zero u)
    (fun u _ => diff_radial_bound hM hb x u hr)
    (mem_univ y) (mem_univ w)
  have hd : w-y = -(z-x) := by unfold w; abel
  rw [he,dist_eq_norm]
  rwa [Real.norm_eq_abs,hd,norm_neg] at hh

theorem Approx.area_cont (m : Approx b Ω E) (hr : 0 < r) :
    Continuous (fun z => m.area (radial z r)) := by
  obtain ⟨M,hM,hb⟩ := roofSlope_bound
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have ht := m.bound.nonneg
  have hp : 0 < 2*M/r*m.total+1 := by positivity
  refine ⟨ε/(2*M/r*m.total+1),div_pos hε hp,?_⟩
  intro z hz
  have hm := m.area_small ((radial_weight z hr).sub (radial_weight x hr))
    (C:=2*M/r*dist z x) (fun y => radial_shift hM hb _ _ y hr)
  rw [m.area_sub (radial_weight z hr) (radial_weight x hr)] at hm
  rw [Real.dist_eq]
  linarith [(lt_div_iff₀ hp).mp hz,show 0 ≤ dist z x from dist_nonneg]

theorem Approx.ratio_cont (m : Approx b Ω E) (hr : 0 < r) :
    Continuous (fun z => m.ratioArea z r) :=
  (continuous_const.mul (m.area_cont hr)).div_const _

#print axioms Approx.ratio_cont

end NonLocalLib.Application.F5.ClassicalArea
