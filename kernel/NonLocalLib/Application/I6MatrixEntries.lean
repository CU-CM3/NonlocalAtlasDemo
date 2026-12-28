module

public import NonLocalLib.Application.I6HessianIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Matrix entries of the principal part

Extend each entry off the physical region with its original Lipschitz bound. Symmetry is only used on the physical region. No smallness condition is placed on the ellipticity contrast.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

theorem comp_frame (v : Plane d) (i : Fin d) : ⟪frame d i,v⟫ = v i := by
  simp [frame,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

theorem rebuild (u : Plane d) : ∑ i, u i • frame d i = u := by
  simpa only [OrthonormalBasis.repr_apply_apply,comp_frame] using (frame d).sum_repr u

theorem rows (M : Plane d →L[ℝ] Plane d) (u v : Plane d) :
    ⟪M u,v⟫ = ∑ j, ∑ k, ⟪M (frame d k),frame d j⟫ * (u k * v j) := by
  rw [← (frame d).sum_inner_mul_inner (M u) v]
  apply Finset.sum_congr rfl
  intro j _
  have hm := congrArg (fun y => ⟪M y,frame d j⟫) (rebuild u)
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left] at hm
  rw [comp_frame,← hm,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem entry_bound (M : Plane d →L[ℝ] Plane d) (j k : Fin d) :
    ‖⟪M (frame d k),frame d j⟫‖ ≤ ‖M‖ := by
  rw [Real.norm_eq_abs]
  apply (abs_real_inner_le_norm _ _).trans
  rw [(frame d).norm_eq_one,mul_one]
  simpa only [(frame d).norm_eq_one,mul_one] using M.le_opNorm (frame d k)

namespace Form
variable (D : Form T B A)

def regularMatrix := (∃ l, LipschitzOnWith l D.diffusion (body T)) ∧
  ∀ᵐ x ∂baseVol T, ∀ u v, ⟪D.diffusion x u,v⟫ = ⟪D.diffusion x v,u⟫

structure Entries (D : Form T B A) where
  a : Fin d → Fin d → Plane d → ℝ
  l : ℝ≥0
  R₀ : ℝ
  nn : 0 ≤ R₀
  lip : ∀ j k, LipschitzWith l (a j k)
  bound : ∀ j k, ∀ x ∈ body T, |a j k x| ≤ R₀
  matchOn : ∀ x ∈ body T, ∀ u v : Plane d,
    ⟪D.diffusion x u,v⟫ = ∑ j, ∑ k, a j k x * (u k * v j)
  symm : ∀ᵐ x ∂baseVol T, ∀ u v, ⟪D.diffusion x u,v⟫ = ⟪D.diffusion x v,u⟫

theorem entries (hm : D.regularMatrix) : Nonempty (Entries D) := by
  obtain ⟨⟨l,hl⟩,hs⟩ := hm
  let e := fun (j k : Fin d) (x : Plane d) => ⟪D.diffusion x (frame d k),frame d j⟫
  have hr (j k) : LipschitzOnWith l (e j k) (body T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    refine le_trans ?_ (hl.dist_le_mul x hx y hy)
    rw [dist_eq_norm,dist_eq_norm]
    unfold e
    rw [← inner_sub_left]
    exact entry_bound (D.diffusion x - D.diffusion y) j k
  choose a hlip he using fun j k => (hr j k).extend_real
  obtain ⟨r,hb⟩ := (compact_body T).exists_bound_of_continuousOn D.smooth
  refine ⟨a,l,max r 0,le_max_right _ _,hlip,?_,?_,hs⟩
  · intro j k x hx
    rw [← he j k hx,← Real.norm_eq_abs]
    exact (entry_bound _ _ _).trans ((hb x hx).trans (le_max_left _ _))
  intro x hx u v
  rw [rows]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun k _ => congrArg (fun z => z * (u k * v j)) (he j k hx)

#print axioms entries

end Form

end NonLocalLib.Application.I6.Graded.Fifth
