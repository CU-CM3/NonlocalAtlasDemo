module

public import NonLocalLib.Application.H4FifthSineOrthogonal
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Cosine shifts on finite packets of the interval spectrum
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

def cosine (M : ℝ) : C(Icc 0 M,ℝ) :=
  ⟨fun z => cos ((π/M)*z.val),(Real.continuous_cos.comp (continuous_const.mul continuous_subtypeVal))⟩

def packet (M : ℝ) : Submodule ℝ C(Icc 0 M,ℝ) := Submodule.span ℝ (range (mode M))

theorem member (M : ℝ) (n : ℕ) : mode M n ∈ packet M := Submodule.subset_span ⟨n,rfl⟩

theorem shift_zero (M : ℝ) : cosine M * mode M 0 = (1/2:ℝ) • mode M 1 := by
  ext z
  change cos ((π/M)*z.val) * wave M 0 z.val = (1/2:ℝ) * wave M 1 z.val
  rw [wave,wave,freq,freq,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,add_mul,one_mul,add_mul,
    sin_add]
  ring

theorem shift (M : ℝ) (n : ℕ) :
    cosine M * mode M (n+1) = (1/2:ℝ) • (mode M (n+2) + mode M n) := by
  ext z
  change cos ((π/M)*z.val) * wave M (n+1) z.val =
    (1/2:ℝ) * (wave M (n+2) z.val + wave M n z.val)
  have hp : freq M (n+2)*z.val = freq M (n+1)*z.val + (π/M)*z.val := by
    unfold freq
    push_cast
    ring
  have hm : freq M n*z.val = freq M (n+1)*z.val - (π/M)*z.val := by
    unfold freq
    push_cast
    ring
  rw [wave,wave,wave,hp,hm,sin_add,sin_sub]
  ring

def multipliers (M : ℝ) : Subalgebra ℝ C(Icc 0 M,ℝ) where
  carrier := {g | ∀ w ∈ packet M, g*w ∈ packet M}
  algebraMap_mem' := by
    intro r w hw
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact (packet M).smul_mem _ hw
  add_mem' := by
    intro g r hg hr w hw
    rw [add_mul]
    exact (packet M).add_mem (hg _ hw) (hr _ hw)
  mul_mem' := by
    intro g r hg hr w hw
    rw [mul_assoc]
    exact hg _ (hr _ hw)

theorem cosine_member (M : ℝ) : cosine M ∈ multipliers M := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    cases k with
    | zero => rw [shift_zero]; exact (packet M).smul_mem _ (member M 1)
    | succ n =>
      rw [shift]
      exact (packet M).smul_mem _ ((packet M).add_mem (member M _) (member M _))
  | zero => rw [mul_zero]; exact (packet M).zero_mem
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact (packet M).add_mem h₁ h₂
  | smul r _ _ h₁ => rw [mul_smul_comm]; exact (packet M).smul_mem r h₁

#print axioms cosine_member

end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
