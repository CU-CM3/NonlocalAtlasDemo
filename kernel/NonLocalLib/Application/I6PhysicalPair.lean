module
public import NonLocalLib.Application.I6PhysicalClosure
public import NonLocalLib.Kernel.PrimitiveAnnihilator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · one-dimensional dual equations for the section and velocity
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

def heightDensity (z : Space F H Y) (s : ℝ) (v : F) (y : ℝ) : ℝ :=
  factor s y * ⟪v,(z y).fst⟫

def fluxDensity (z : Space F H Y) (s : ℝ) (x : H) (y : ℝ) : ℝ :=
  factor s y * ⟪x,(z y).snd⟫

theorem factor_mem (S : Scale s Y) : MemLp (factor s) 2 (measure Y) :=
  (memLp_two_iff_integrable_sq (factor_meas s).aestronglyMeasurable).mpr (factor_int S)

omit [InnerProductSpace ℝ H] in
theorem heightDensity_int (S : Scale s Y) (z : Space F H Y) (v : F) :
    IntervalIntegrable (heightDensity z s v) volume 0 Y :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le S.height.le).mpr
    ((factor_mem S).integrable_mul ((fst_mem z).const_inner v))

omit [InnerProductSpace ℝ F] in
theorem fluxDensity_int (S : Scale s Y) (z : Space F H Y) (x : H) :
    IntervalIntegrable (fluxDensity z s x) volume 0 Y :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le S.height.le).mpr
    ((factor_mem S).integrable_mul ((snd_mem z).const_inner x))

omit [InnerProductSpace ℝ F] in
theorem pair_velocity_int (S : Scale s Y) (z : Space F H Y) (x : H) :
    IntervalIntegrable (fun y => ⟪x,velocity s z y⟫) volume 0 Y :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le S.height.le).mpr
    ((innerSL ℝ x).integrable_comp (velocity_int S z).1)

theorem pair_primitive [CompleteSpace H] (S : Scale s Y) {z : Space F H Y}
    (hz : Compatible B s z) (x : H) :
    (fun y => ⟪x,B.inc (slice s z y)⟫) =ᵐ[measure Y]
      fun y => ∫ t in Y..y, ⟪x,velocity s z t⟫ := by
  filter_upwards [hz,ae_restrict_mem measurableSet_Ioc] with y he hy
  rw [he,path]
  have hu := (velocity_int S z).mono_set (uIcc_subset_uIcc right_mem_uIcc
    (show y ∈ uIcc (0:ℝ) Y from by rw [uIcc_of_le S.height.le]; exact Ioc_subset_Icc_self hy))
  exact ((innerSL ℝ x).intervalIntegral_comp_comm hu).symm

theorem pair_ramp (B : Base H F) (S : Scale s Y) (z : Space F H Y) (v : F)
    (hr : r ∈ Icc (0:ℝ) Y) :
    ⟪atom B S r v,z⟫ = ∫ y in (0:ℝ)..r, heightDensity z s v y * (y-r) +
      fluxDensity z s (B.inc v) y := by
  have he : Iic r ∩ Ioc 0 Y = Ioc 0 r := by
    ext y
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hr.2⟩⟩
  rw [L2.inner_def,intervalIntegral.integral_of_le hr.1]
  refine (integral_congr_ae (g := (Iic r).indicator
    (fun y => heightDensity z s v y * (y-r) + fluxDensity z s (B.inc v) y)) ?_).trans ?_
  · filter_upwards [atom_rep B S r v] with y ha
    rw [ha,ramp]
    by_cases h : y ≤ r
    · rw [ite_eq_left h,indicator_of_mem (mem_Iic.mpr h),real_inner_smul_left,
        WithLp.prod_inner_apply]
      change factor s y * (⟪(y-r) • v,(z y).fst⟫ + ⟪B.inc v,(z y).snd⟫) = _
      rw [heightDensity,fluxDensity,real_inner_smul_left]
      ring
    rw [ite_eq_right h,indicator_of_notMem (mt mem_Iic.mp h),inner_zero_left]
  rw [integral_indicator measurableSet_Iic,measure,Measure.restrict_restrict measurableSet_Iic,he]

#print axioms factor_mem
#print axioms heightDensity_int
#print axioms fluxDensity_int
#print axioms pair_velocity_int
#print axioms pair_primitive
#print axioms pair_ramp

end NonLocalLib.Application.I6.Graded.Cylinder
