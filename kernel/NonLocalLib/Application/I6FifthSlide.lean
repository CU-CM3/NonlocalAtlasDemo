module

public import NonLocalLib.Application.I6FifthNormalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A pair of interior disks for arbitrary coplanar vertices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet.Disk
variable {U : Sheet d} (D : Disk U)

variable (p : Plane d)

def weight := (D.r / 4) / (dist p D.z + D.r)

theorem weight_pos : 0 < D.weight p :=
  div_pos (div_pos D.pos (by norm_num)) (add_pos_of_nonneg_of_pos dist_nonneg D.pos)

def slide := D.z + D.weight p • (p-D.z)

theorem near : dist (D.slide p) D.z < D.r / 4 := by
  rw [slide,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (D.weight_pos p).le,← dist_eq_norm,weight,div_mul_eq_mul_div]
  have he := D.pos
  rw [div_lt_iff₀ (add_pos_of_nonneg_of_pos dist_nonneg he)]
  nlinarith

def shift (hp : U.level p = 0) : U.Disk where
  z := D.slide p
  r := D.r / 2
  pos := half_pos D.pos
  ℓ := D.ℓ
  flat x := by
    rw [D.flat] at hp
    rw [D.flat,slide,← sub_sub,map_sub D.ℓ (x-D.z),map_smul,hp,smul_zero,sub_zero]
  sub x hx ht := D.sub x hx ((dist_triangle x (D.slide p) D.z).trans_lt (by
    linarith only [D.pos,D.near p,ht]))

theorem slide_eval (g : Plane d) :
    ⟪g,D.slide p⟫ = ⟪g,D.z⟫ + D.weight p * (⟪g,p⟫-⟪g,D.z⟫) := by
  rw [slide,inner_add_right,real_inner_smul_right,inner_sub_right]

#print axioms shift

end Sheet.Disk

end NonLocalLib.Application.I6.Graded.Fifth
