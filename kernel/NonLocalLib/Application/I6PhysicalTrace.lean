module
public import NonLocalLib.Application.I6PhysicalSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · slice evaluation and the bottom trace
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

def probe (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (S : Scale s Y) (t : ℝ) (x : H) : Space F H Y :=
  ((testing_mem F S x).indicator (s := Ioi t) measurableSet_Ioi.nullMeasurableSet).toLp _

theorem probe_rep (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (S : Scale s Y) (t : ℝ) (x : H) :
    ⇑(probe F S t x) =ᵐ[measure Y] (Ioi t).indicator (testing F s x) :=
  ((testing_mem F S x).indicator measurableSet_Ioi.nullMeasurableSet).coeFn_toLp

theorem probe_zero (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (S : Scale s Y) (x : H) : probe F S 0 x = dual F S x := by
  apply Lp.ext
  filter_upwards [probe_rep F S 0 x,dual_rep F S x,ae_restrict_mem measurableSet_Ioc]
    with y hp hd hy
  rw [hp,hd,indicator_of_mem (mem_Ioi.mpr hy.1)]

variable [CompleteSpace H]

theorem path_test (S : Scale s Y) (z : Space F H Y) (ht : t ∈ Icc (0:ℝ) Y) (x : H) :
    ⟪x,path z s t⟫ = ⟪probe F S t x,z⟫ := by
  have hi := (velocity_int S z).mono_set
    (uIcc_subset_uIcc (show t ∈ uIcc (0:ℝ) Y from by rwa [uIcc_of_le S.height.le])
      right_mem_uIcc)
  have he : Ioi t ∩ Ioc 0 Y = Ioc t Y := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans_lt h.1,h.2⟩⟩
  rw [path,intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht.2,
    inner_neg_right,← integral_inner hi.1,← integral_neg,L2.inner_def]
  symm
  refine (integral_congr_ae (g := (Ioi t).indicator (fun y => -⟪x,velocity s z y⟫)) ?_).trans ?_
  · filter_upwards [probe_rep F S t x] with y hp
    rw [hp]
    by_cases h : y ∈ Ioi t
    · rw [indicator_of_mem h,indicator_of_mem h,testing,real_inner_smul_left,
        WithLp.prod_inner_apply]
      change reciprocal s y * (⟪(0:F),(z y).fst⟫ + ⟪-x,(z y).snd⟫) = _
      rw [inner_zero_left,zero_add,inner_neg_left,mul_neg,velocity,real_inner_smul_right]
    rw [indicator_of_notMem h,indicator_of_notMem h,inner_zero_left]
  rw [integral_indicator measurableSet_Ioi,measure,Measure.restrict_restrict measurableSet_Ioi,he]

/-- The bounded bottom operator is evaluation of the absolutely continuous
representative of the state, including for nonsmooth finite-energy data. -/
theorem path_bottom [CompleteSpace F] (S : Scale s Y) (z : Space F H Y) :
    path z s 0 = bottom S z := by
  apply ext_inner_left ℝ
  intro x
  rw [path_test S z (left_mem_Icc.mpr S.height.le),probe_zero,bottom,
    ContinuousLinearMap.adjoint_inner_right]

#print axioms probe_rep
#print axioms probe_zero
#print axioms path_test
#print axioms path_bottom

end NonLocalLib.Application.I6.Graded.Cylinder
