module

public import NonLocalLib.Application.H4FifthSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Pointwise scalar Caputo derivatives recover the vector convolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {D : Type*} [TopologicalSpace D] [CompactSpace D]
   {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ}

namespace Wave

variable (h : Wave β u d)

theorem caputo_at (hβ : β ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (z : D) :
    conv (kernel β) h.velocity t z = conv (kernel β) (fun r => d (r,z)) t := by
  have hi := project_caputo (ContinuousMap.evalCLM ℝ z) h.velocity_growth hβ ht
  apply hi.trans
  rw [conv,conv,intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro r hr
  exact congrArg (kernel β r • ·) (h.velocity_at (sub_pos.mpr hr.2) z)

end Wave

def TestClass (β : ℝ) (μ : ℕ → ℝ) (J : ℕ → C(D,ℝ) →L[ℝ] ℝ)
    (h : Wave β u d) :=
  ∀ t > 0, ∃ w : C(D,ℝ), (∀ z, conv (kernel β) (fun s => d (s,z)) t = w z) ∧
    ∀ n, J n w = -μ n * J n (h.state t)

theorem TestClass.equation {h : Wave β u d} {J : ℕ → C(D,ℝ) →L[ℝ] ℝ}
    (hβ : β ∈ Ioo (0:ℝ) 1) (he : TestClass β μ J h) :
    Fractional β μ J h.state h.velocity := by
  intro n t ht
  obtain ⟨w,hw,hh⟩ := he t ht
  have hv : conv (kernel β) h.velocity t = w :=
    ContinuousMap.ext fun z => (h.caputo_at hβ ht z).trans (hw z)
  rw [hv,hh]

-- claim: H4-t3-1@1
/-- Comparison of two space-time functions by testing their scalar
Caputo equations. Only continuity, the initial growth bound and the
spatial test identities are needed. -/
theorem space_unique (hβ : β ∈ Ioo (0:ℝ) 1) (hμ : ∀ n, 0 ≤ μ n)
    {J : ℕ → C(D,ℝ) →L[ℝ] ℝ} (hj : Separates J)
    (h : Wave β u d) (g : Wave β v e)
    (he : TestClass β μ J h) (hg : TestClass β μ J g)
    (hz : ∀ z, u (0,z) = v (0,z)) (ht : 0 < t) (z : D) :
    u (t,z) = v (t,z) :=
  DFunLike.congr_fun (fractional hβ.2 hμ hj (h.time hβ.1) (g.time hβ.1)
    (he.equation hβ) (hg.equation hβ) (ContinuousMap.ext hz) ht) z

#print axioms space_unique

end Unique

end NonLocalLib.Application.H4.Fifth
