module

public import NonLocalLib.Application.H4FifthSinePackets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Uniform density after multiplying a continuous function by the ground state
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
namespace Sine
variable {M : ℝ} {ν : Measure (Icc 0 M)} [IsFiniteMeasure ν]

theorem phase (hM : 0 < M) (x : Icc 0 M) :
    (π/M)*x.val ∈ Icc (0:ℝ) π := by
  have h := div_pos pi_pos hM
  exact ⟨mul_nonneg h.le x.property.1,(mul_le_mul_of_nonneg_left x.property.2 h.le).trans_eq
    (div_mul_cancel₀ π hM.ne')⟩

theorem separates (hM : 0 < M) : (multipliers M).SeparatesPoints := by
  intro x y hxy
  refine ⟨cosine M,⟨_,cosine_member M,rfl⟩,fun he => hxy ?_⟩
  exact Subtype.ext (mul_left_cancel₀ (div_pos pi_pos hM).ne'
    (Real.strictAntiOn_cos.injOn (phase hM x) (phase hM y) he))

theorem packet_closure (hM : 0 < M) (f : C(Icc 0 M,ℝ)) :
    f * mode M 0 ∈ (packet M).topologicalClosure := by
  have he : f ∈ (multipliers M).topologicalClosure :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ (separates hM) f
  have hi := member M 0
  have h₀ : Continuous (fun z : C(Icc 0 M,ℝ) => z * mode M 0) :=
    continuous_id.mul continuous_const
  exact closure_minimal (s := (multipliers M : Set C(Icc 0 M,ℝ)))
    (t := (fun z => z * mode M 0) ⁻¹' ((packet M).topologicalClosure : Set C(Icc 0 M,ℝ)))
    (fun z hz => (packet M).le_topologicalClosure (hz _ hi))
    ((packet M).isClosed_topologicalClosure.preimage h₀) he

theorem ground (hM : 0 < M) {z : Icc 0 M} (hz : z.val ∈ Ioo 0 M) :
    0 < mode M 0 z := by
  have hp := div_pos pi_pos hM
  change 0 < wave M 0 z.val
  rw [wave,freq,Nat.cast_zero,zero_add,one_mul]
  exact mul_pos (amp_pos hM) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hz.1)
    ((mul_lt_mul_of_pos_left hz.2 hp).trans_eq (div_mul_cancel₀ _ hM.ne')))

#print axioms packet_closure

end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
