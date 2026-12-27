module

public import NonLocalLib.Application.I6GradedAssemble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching the weighted norm on the entire slab to the sum of the finite element energies
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

variable {L : ℕ → ℝ} {w : ℕ → F} {n i j : ℕ}


theorem profile_norm (B : Base H F) (S : Scale s Y)
    (hg : 0 < γ) (hM : 0 < M) (hw : w M = 0) :
    ‖profile B S (level Y γ M) M w‖^2 = B.tensor s Y γ M w / constant s := by
  let L := level Y γ M
  let f := profile B S L M w
  have hL : StrictMono L := level_strict S.height hg hM
  have hc (k : ℕ) (hk : k < M) : Ioc (L k) (L (k+1)) ⊆ Ioc 0 Y :=
    Ioc_subset_Ioc (level_range S.height hg hM hk.le).1 (level_range S.height hg hM hk).2
  have hi : IntegrableOn (fun y => ‖f y‖^2) (Ioc 0 Y) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a:=L) (n:=M)
    (fun k hk => (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (hL (Nat.lt_succ_self k)).le).mpr (hi.mono_set (hc k hk)))
  rw [show L 0 = 0 from level_zero hg Y M,show L M = Y from level_top hM Y γ,
    intervalIntegral.integral_of_le S.height.le] at hsum
  rw [square,Base.tensor,Finset.sum_div]
  refine hsum.symm.trans (Finset.sum_congr rfl ?_)
  intro k hk
  have hle := (hL (Nat.lt_succ_self k)).le
  rw [← intervalIntegral.integral_div,intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle]
  have hk' := Finset.mem_range.mp hk
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (hc k hk') (profile_rep B S hL hk' hw)] with y hy he
  have hy0 := (hc k hk' hy).1
  change ‖profile B S L M w y‖^2 = B.cell s (L k) (L (k+1)) (w k) (w (k+1)) y / _
  rw [he hy,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,factor_sq S.order hy0.le,
    WithLp.prod_norm_sq_eq_of_L2,Base.cell]
  exact div_mul_eq_mul_div _ _ _

end Cylinder

end NonLocalLib.Application.I6.Graded
