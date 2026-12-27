module

public import NonLocalLib.Application.H7SideAverages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual cell projection has the required local translation bounds
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid
open NonLocalLib.Kernel.Optimality
open NonLocalLib.Application.I6.Graded.Cylinder

namespace Uniform
variable (G : Uniform ι h)

theorem local_bound {u : Pivot} (hs : Small u h r) (hr : 0 ≤ r) :
    ‖G.residual u‖ ≤ 2*r := by
  choose m hm he using fun j => G.mean_formula j u
  rw [residual_apply]
  apply mesh_mass G.size hs hr
  filter_upwards [G.cover,ae_all_iff.mpr he,Lp.coeFn_sub u (G.mean u)] with x hx hall hd hi
  obtain ⟨j,hj⟩ := hx
  rw [hd,Pi.sub_apply,hall j hj]
  exact ((G.C j).variance u (hm j) _).trans ((G.C j).localize u hj hi)

omit [CompleteSpace H]
variable (A : Reading L T e)

def rest := A.J.symm.toLinearEquiv.toLinearMap.comp
  (G.residual.comp A.J.toLinearEquiv.toLinearMap)

theorem read_rest (u : H) : A.J (G.rest A u) = A.J u-G.mean (A.J u) :=
  A.J.apply_symm_apply _

theorem stable (u : H) : G.rest A (G.rest A u) = G.rest A u := by
  apply A.J.injective
  have hm : G.mean (G.mean (A.J u)) = G.mean (A.J u) :=
    Submodule.starProjection_eq_self_iff.mpr (G.mean_mem _)
  rw [read_rest,read_rest,map_sub,hm,sub_self,sub_zero]

theorem symmetric (x y : H) : ⟪G.rest A x,y⟫ = ⟪x,G.rest A y⟫ := by
  have he : ⟪G.mean (A.J x),A.J y⟫ = ⟪A.J x,G.mean (A.J y)⟫ :=
    G.flat.inner_starProjection_left_eq_right _ _
  rw [← A.J.inner_map_map,← A.J.inner_map_map x,read_rest,read_rest,inner_sub_left,
    inner_sub_right,he]

theorem immediate (u : H) (h₁ : ∀ t ∈ Icc 0 h, ‖L.S.move t u-u‖ ≤ r) :
    ‖G.rest A u‖ ≤ 2*r := by
  rw [← A.J.norm_map,read_rest,← residual_apply]
  apply G.local_bound _ ((norm_nonneg _).trans (h₁ 0 ⟨le_rfl,G.size.1.le⟩))
  intro t ht
  exact (A.jump_le ⟨ht.1.le,ht.2.trans G.size.2⟩ u).trans
    (pow_le_pow_left₀ (norm_nonneg _) (h₁ t ⟨ht.1.le,ht.2⟩) 2)

theorem reflected (u : H) (h₁ : ∀ t ∈ Icc 0 h, ‖T.S.move t u-u‖ ≤ r) :
    ‖G.rest A u‖ ≤ 2*r := by
  rw [← A.J.norm_map,read_rest,← residual_apply]
  apply G.local_bound _ ((norm_nonneg _).trans (h₁ 0 ⟨le_rfl,G.size.1.le⟩))
  intro t ht
  exact (A.back_le ⟨ht.1.le,ht.2.trans G.size.2⟩ u).trans
    (pow_le_pow_left₀ (norm_nonneg _) (h₁ t ⟨ht.1.le,ht.2⟩) 2)

end Uniform

end UnitGrid

end NonLocalLib.Application.H7.OneSided
