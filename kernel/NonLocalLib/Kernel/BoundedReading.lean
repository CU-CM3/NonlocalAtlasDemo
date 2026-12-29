module
public import NonLocalLib.Kernel.BondFourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded directional observables are integrable for finite bond measures
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

theorem angle_int {μ : Measure (Body d)} [IsFiniteMeasure μ] (hq : ‖q‖ = 1)
    {G : Body d → ℝ} (hG : Continuous G) : Integrable (fun ξ => G (direction q ξ)) μ := by
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:Body d) 1).exists_bound_of_continuousOn hG.continuousOn
  exact (integrable_const M).mono' (hG.measurable.comp (direction_meas q)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => hM _ (mem_sphere_zero_iff_norm.mpr (dir_unit hq ξ)))

theorem quad_int {μ : Measure (Body d)} [IsFiniteMeasure μ] (hq : ‖q‖ = 1)
    (x y u v : Body d) :
    Integrable (fun ξ => product4 x y u v (direction q ξ)) μ :=
  angle_int hq (G:=product4 x y u v) (by unfold product4; fun_prop)

#print axioms angle_int
#print axioms quad_int

end NonLocalLib.Kernel.Slicing
