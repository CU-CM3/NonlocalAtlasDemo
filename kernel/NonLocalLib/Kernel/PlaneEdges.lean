module
public import NonLocalLib.Kernel.PlaneOrientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing intersections with distinct supporting hyperplanes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K : Set E}

variable {n w : E} {a b : ℝ}

def cut (n : E) (a : ℝ) (w : E) (b : ℝ) : AffineSubspace ℝ (Screen n) where
  carrier := {z | ⟪w,lift n a z⟫ = b}
  smul_vsub_vadd_mem' := by
    intro c x y z hx hy hz
    simp only [vsub_eq_sub,vadd_eq_add,mem_ofPred_eq,lift,point,Submodule.coe_add,
      Submodule.coe_smul_of_tower,Submodule.coe_sub,inner_add_right,
      real_inner_smul_right,inner_sub_right] at hx hy hz ⊢
    linear_combination c * hx - c * hy + hz

theorem realize_plane (hn : ‖n‖ = 1) {x : E} (hx : ⟪n,x⟫ = a) :
    ∃ z, lift n a z = x := by
  have hz : x - a • n ∈ (ℝ ∙ n)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,hx,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    ring
  exact ⟨⟨_,hz⟩,sub_add_cancel ..⟩

theorem cut_proper (hn : ‖n‖ = 1) (h : ∃ x, ⟪n,x⟫ = a ∧ ⟪w,x⟫ ≠ b) :
    cut n a w b ≠ ⊤ := by
  obtain ⟨x,hx,hw⟩ := h
  obtain ⟨z,rfl⟩ := realize_plane hn hx
  intro heq
  have hz : z ∈ cut n a w b := by rw [heq]; exact AffineSubspace.mem_top ..
  exact hw hz

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem edge_null (hn : ‖n‖ = 1) (h : ∃ x, ⟪n,x⟫ = a ∧ ⟪w,x⟫ ≠ b) :
    area n a {x | ⟪w,x⟫ = b} = 0 := by
  have hm : MeasurableSet {x | ⟪w,x⟫ = b} :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  rw [area,Measure.map_apply (cont_lift n a).measurable hm]
  exact Measure.addHaar_affineSubspace volume _ (cut_proper hn h)

#print axioms realize_plane
#print axioms cut_proper
#print axioms edge_null

end NonLocalLib.Kernel.Slicing
