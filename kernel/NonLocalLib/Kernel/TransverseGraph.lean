module
public import NonLocalLib.Kernel.TraceColumn
public import NonLocalLib.Kernel.TransverseCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transverse chart patches have a Lipschitz inverse to their projection
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hit_distance (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (x y : E) :
    dist (hit e n 0 x) (hit e n 0 y) ≤ (1+1/|⟪n,e⟫|) * dist x y := by
  have hh : hit e n 0 x - hit e n 0 y = (x-y) + (-⟪n,x-y⟫/⟪n,e⟫) • e := by
    rw [hit,hit,zero_sub,zero_sub,inner_sub_right,neg_sub',sub_div,sub_smul]
    abel
  rw [dist_eq_norm,hh,dist_eq_norm]
  apply (norm_add_le _ _).trans
  rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_div,abs_neg,add_mul,one_mul,
    one_div,inv_mul_eq_div]
  exact add_le_add_right (div_le_div_of_nonneg_right
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [hn,one_mul])) (abs_nonneg _)) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem graph_of_patch (he : ‖e‖ = 1) {N : E → E} (hp : patch J N e 2) :
    ∃ L, 0 < L ∧ graphControl J e L := by
  obtain ⟨n,hn,ht,hg,_⟩ := hp
  refine ⟨2*(1+1/|⟪n,e⟫|),by positivity,?_⟩
  intro z z' t t' h h'
  apply (length_control he ht one_lt_two hg h' h).2.trans
  rw [hit_line ht,hit_line ht,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hit_distance he hn z'.val z.val) (by norm_num)

#print axioms hit_distance
#print axioms graph_of_patch

end NonLocalLib.Kernel.Slicing
