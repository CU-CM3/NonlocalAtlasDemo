module
public import NonLocalLib.Application.I6PhysicalRamps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · the graph of the vertical derivative is linear
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Cylinder
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable {t r : ℝ}

variable [CompleteSpace H] {z w : Space F H Y}

theorem compatible_zero (B : Base H F) (S : Scale s Y) :
    Compatible B s (0 : Space F H Y) := by
  filter_upwards [Lp.coeFn_zero (Pair F H) 2 (measure Y),ae_restrict_mem measurableSet_Ioc]
    with y hz hy
  apply ext_inner_left ℝ
  intro x
  rw [path_test S _ (Ioc_subset_Icc_self hy),inner_zero_right,slice,hz]
  change ⟪x,B.inc (reciprocal s y • (0:F))⟫ = _
  rw [smul_zero,map_zero,inner_zero_right]

theorem Compatible.add (hz : Compatible B s z) (hw : Compatible B s w)
    (S : Scale s Y) : Compatible B s (z+w) := by
  filter_upwards [hz,hw,Lp.coeFn_add z w,ae_restrict_mem measurableSet_Ioc] with y ha hb he hy
  have ht := Ioc_subset_Icc_self hy
  have hu : slice s (z+w) y = slice s z y + slice s w y := by
    rw [slice,he,Pi.add_apply]
    exact smul_add (reciprocal s y) (z y).fst (w y).fst
  apply ext_inner_left ℝ
  intro x
  rw [hu,map_add,ha,hb,inner_add_right,path_test S z ht,path_test S w ht,
    path_test S _ ht,inner_add_right]

theorem Compatible.smul (hz : Compatible B s z) (S : Scale s Y) (c : ℝ) :
    Compatible B s (c • z) := by
  filter_upwards [hz,Lp.coeFn_smul c z,ae_restrict_mem measurableSet_Ioc] with y ha he hy
  have ht := Ioc_subset_Icc_self hy
  have hu : slice s (c • z) y = c • slice s z y := by
    rw [slice,he,Pi.smul_apply]
    exact smul_comm (reciprocal s y) c (z y).fst
  apply ext_inner_left ℝ
  intro x
  rw [hu,map_smul,ha,real_inner_smul_right,path_test S z ht,path_test S _ ht,
    real_inner_smul_right]

theorem Compatible.sub (hz : Compatible B s z) (hw : Compatible B s w)
    (S : Scale s Y) : Compatible B s (z-w) := by
  simpa [sub_eq_add_neg] using hz.add (hw.smul S (-1)) S

def graph (B : Base H F) (S : Scale s Y) : Submodule ℝ (Space F H Y) where
  carrier := {z | Compatible B s z}
  zero_mem' := compatible_zero B S
  add_mem' := fun ha hb => Compatible.add ha hb S
  smul_mem' := fun c _ hz => Compatible.smul hz S c

#print axioms compatible_zero
#print axioms Compatible.add
#print axioms Compatible.smul
#print axioms Compatible.sub

end NonLocalLib.Application.I6.Graded.Cylinder
