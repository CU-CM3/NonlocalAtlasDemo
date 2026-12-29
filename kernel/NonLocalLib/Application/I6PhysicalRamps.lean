module
public import NonLocalLib.Application.I6PhysicalTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · reconstruction on the generating ramps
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

variable [CompleteSpace H]

theorem path_atom (B : Base H F) (S : Scale s Y) (v : F) (hr : r ∈ Icc (0:ℝ) Y)
    (ht : t ∈ Icc (0:ℝ) Y) :
    path (atom B S r v) s t = (-max (r-t) 0) • B.inc v := by
  have hi : Iic r ∩ Ioc t Y = Ioc t r := by
    ext y
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hr.2⟩⟩
  have hm : Ioc t Y ⊆ Ioc 0 Y := Ioc_subset_Ioc_left ht.1
  rw [path,intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht.2,neg_smul]
  congr 1
  refine (integral_congr_ae (g := (Iic r).indicator (fun _ => B.inc v)) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hm (atom_rep B S r v),
      ae_restrict_mem measurableSet_Ioc] with y hp hy
    rw [velocity,hp,ramp]
    by_cases h : y ≤ r
    · rw [ite_eq_left h,indicator_of_mem (mem_Iic.mpr h)]
      change reciprocal s y • factor s y • B.inc v = _
      rw [smul_smul,cancellation S.order (hm hy).1,one_smul]
    rw [ite_eq_right h,indicator_of_notMem (mt mem_Iic.mp h)]
    exact smul_zero _
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,hi,
    setIntegral_const,Real.volume_real_Ioc]

theorem compatible_atom (B : Base H F) (S : Scale s Y) (v : F) (hr : r ∈ Icc (0:ℝ) Y) :
    Compatible B s (atom B S r v) := by
  filter_upwards [atom_rep B S r v,ae_restrict_mem measurableSet_Ioc] with y hp hy
  rw [path_atom B S v hr (Ioc_subset_Icc_self hy),slice,hp,ramp]
  by_cases h : y ≤ r
  · rw [ite_eq_left h,max_eq_left (sub_nonneg.mpr h),neg_sub]
    change B.inc (reciprocal s y • factor s y • (y-r) • v) = _
    rw [smul_smul,cancellation S.order hy.1,one_smul,map_smul]
  rw [ite_eq_right h,max_eq_right (sub_nonpos.mpr (not_le.mp h).le),neg_zero,zero_smul]
  change B.inc (reciprocal s y • (0:F)) = _
  rw [smul_zero,map_zero]

#print axioms path_atom
#print axioms compatible_atom

end NonLocalLib.Application.I6.Graded.Cylinder
