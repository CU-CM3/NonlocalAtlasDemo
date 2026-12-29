module
public import NonLocalLib.Application.I6GradedCompletion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import NonLocalLib.Kernel.BochnerPath
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · unweighted sections in the base energy space and vertical velocities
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

def slice (s : ℝ) (z : Space F H Y) (y : ℝ) : F := reciprocal s y • (z y).fst

def velocity (s : ℝ) (z : Space F H Y) (y : ℝ) : H := reciprocal s y • (z y).snd

def path (z : Space F H Y) (s t : ℝ) : H := ∫ y in Y..t, velocity s z y

def Compatible (B : Base H F) (s : ℝ) (z : Space F H Y) : Prop :=
  ∀ᵐ y ∂measure Y, B.inc (slice s z y) = path z s y

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ H] in
theorem fst_mem (z : Space F H Y) : MemLp (fun y => (z y).fst) 2 (measure Y) :=
  (Lp.memLp z).mono ((WithLp.continuous_fst 2 F H).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable z)) (Eventually.of_forall fun y => WithLp.norm_fst_le F (z y))

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ H] in
theorem snd_mem (z : Space F H Y) : MemLp (fun y => (z y).snd) 2 (measure Y) :=
  (Lp.memLp z).mono ((WithLp.continuous_snd 2 F H).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable z)) (Eventually.of_forall fun y => WithLp.norm_snd_le F (z y))

theorem reciprocal_mem (S : Scale s Y) : MemLp (reciprocal s) 2 (measure Y) :=
  (memLp_two_iff_integrable_sq (reciprocal_meas s).aestronglyMeasurable).mpr
    (reciprocal_int S)

omit [InnerProductSpace ℝ H] in
theorem slice_int (S : Scale s Y) (z : Space F H Y) : Integrable (slice s z) (measure Y) :=
  memLp_one_iff_integrable.mp ((reciprocal_mem S).smul (fst_mem z))

omit [InnerProductSpace ℝ F] in
theorem velocity_int (S : Scale s Y) (z : Space F H Y) :
    IntervalIntegrable (velocity s z) volume 0 Y :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le S.height.le).mpr
    (memLp_one_iff_integrable.mp ((reciprocal_mem S).smul (snd_mem z)))

omit [InnerProductSpace ℝ F] in
theorem path_ac [CompleteSpace H] (S : Scale s Y) (z : Space F H Y) :
    AbsolutelyContinuousOnInterval (path z s) 0 Y :=
  NonLocalLib.Kernel.Primitive.primitive_ac (velocity_int S z) right_mem_uIcc

omit [InnerProductSpace ℝ F] in
theorem path_top (z : Space F H Y) (s : ℝ) : path z s Y = 0 :=
  intervalIntegral.integral_same

omit [InnerProductSpace ℝ F] in
theorem path_velocity [CompleteSpace H] (S : Scale s Y) (z : Space F H Y) :
    ∀ᵐ y ∂measure Y, HasDerivAt (path z s) (velocity s z y) y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (velocity_int S z).ae_hasDerivAt_integral] with y hy he
  exact he (by rw [uIcc_of_le S.height.le]; exact Ioc_subset_Icc_self hy) Y right_mem_uIcc

#print axioms fst_mem
#print axioms snd_mem
#print axioms reciprocal_mem
#print axioms slice_int
#print axioms velocity_int
#print axioms path_ac
#print axioms path_top
#print axioms path_velocity

end NonLocalLib.Application.I6.Graded.Cylinder
