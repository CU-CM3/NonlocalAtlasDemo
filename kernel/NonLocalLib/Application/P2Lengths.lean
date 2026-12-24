module

public import NonLocalLib.Application.P2
public import NonLocalLib.Kernel.Trajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P2Lengths
open MeasureTheory NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X]

def state (M : X → Vec3) (y : X → ℝ) := fun x => y x • M x

/-- A unit direction has a derivative tangent to the sphere. -/
theorem tangent {M : ℝ → Vec3} {M' : Vec3} {r : ℝ}
    (hn : ∀ s, ‖M s‖ = 1) (hd : HasDerivAt M M' r) :
    ⟪M r, M'⟫ = 0 := by
  have h := hd.norm_sq
  simp only [hn, one_pow] at h
  linarith only [h.unique (hasDerivAt_const r (1 : ℝ))]

/-- The power of an ordinary bond force along a path with varying lengths
and directions only sees the rates of change in length. -/
theorem variation {M : ℝ → Vec3} {M' : Vec3} {r : ℝ} (y y' τ : ℝ)
    (hn : ∀ s, ‖M s‖ = 1) (hd : HasDerivAt M M' r) :
    ⟪τ • M r, y • M' + y' • M r⟫ = τ * y' := by
  rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    tangent hn hd, real_inner_self_eq_norm_sq, hn]
  ring

-- claim: P2-result-5@1
/-- Proposition 11.1, (71), (76)–(79). For a fixed length state y,
suppose a differentiable unit-direction path joins M to N, and assume
the usual elastic chain rule along it with ordinary force τ(s,x) M(s,x).
Then W is constant between those two directions. This gives independence
from orientations on connected families of admissible paths. Existence
of such paths in the full state space and identification of a Fréchet
gradient on the length space remain open. -/
theorem independent (μ : Measure X) (W : (X → Vec3) → ℝ)
    (y : X → ℝ) (M N : X → Vec3) (u du : ℝ → X → Vec3) (τ : ℝ → X → ℝ)
    (hM : u 0 = M) (hN : u 1 = N) (hun : ∀ s x, ‖u s x‖ = 1)
    (hu : ∀ s x, HasDerivAt (fun r => u r x) (du s x) s)
    (hW : ∀ s, HasDerivAt (fun r => W (state (u r) y))
      (∫ x, ⟪τ s x • u s x, y x • du s x⟫ ∂μ) s) :
    W (state M y) = W (state N y) := by
  have h (s : ℝ) : HasDerivAt (fun r => W (state (u r) y)) 0 s := by
    have hz (x : X) : ⟪τ s x • u s x, y x • du s x⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right,
        tangent (M := fun r => u r x) (fun r => hun r x) (hu s x), mul_zero, mul_zero]
    simpa only [hz, integral_zero] using hW s
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)
    (show ContinuousOn (fun r => W (state (u r) y)) (Set.Icc (0 : ℝ) 1) from
      fun s _ => (h s).continuousAt.continuousWithinAt)
    (fun s _ => h s) (intervalIntegrable_const)
  rw [intervalIntegral.integral_zero, hM, hN] at he
  exact (sub_eq_zero.mp he.symm).symm
#print axioms independent

end NonLocalLib.Application.P2Lengths
