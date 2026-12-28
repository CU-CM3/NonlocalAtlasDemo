module

public import NonLocalLib.Application.I6FifthRays
public import NonLocalLib.Application.I6FifthPolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straight inward segments and the outer radial shell
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Hub
variable (P : Hub T)

variable {δ : ℝ}

def ray (δ : ℝ) (z : Plane d) : Ray d := (z,(- (δ/2)) • (z-P.o))

theorem ray_cont (δ : ℝ) : Continuous (P.ray δ) := by unfold ray; fun_prop

theorem track (δ : ℝ) (z : Plane d) (t : ℝ) :
    walk (P.ray δ z) t = P.expand (1-δ/2*t) z := by
  simp only [walk,ray,expand,smul_smul,smul_neg,neg_smul,sub_smul,one_smul]
  rw [mul_comm t]
  abel

theorem sample_cont {g : Plane d → ℝ} (hg : Continuous g) : Continuous (sample g) := by
  exact continuous_parametric_integral_of_continuous
    (f := fun z : Ray d => fun t : ℝ => g (walk z t))
    (by unfold Function.uncurry walk; fun_prop) isCompact_Icc

def shell (δ : ℝ) := Icc (1-δ/2) 1

theorem in_shell (hδ : δ ∈ Ioc (0:ℝ) 1) : shell δ ⊆ Icc (0:ℝ) 1 :=
  Icc_subset_Icc_left (by linarith only [hδ.2])

theorem travel (g : Plane d → ℝ) (hδ : 0 < δ) (z : Plane d) :
    δ/2 * sample g (P.ray δ z) = ∫ r in shell δ, g (P.expand r z) := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun r => g (P.expand (1-r) z)) (δ/2)
  rw [smul_eq_mul,mul_zero,mul_one,
    intervalIntegral.integral_comp_sub_left (fun r => g (P.expand r z)) 1,
    sub_zero,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by linarith only [hδ]),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at he
  simpa only [sample,P.track,shell] using he

theorem line (z : Plane d) : Continuous (fun r : ℝ => P.expand r z) := by
  unfold expand
  fun_prop

#print axioms travel

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
