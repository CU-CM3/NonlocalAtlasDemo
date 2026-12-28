module

public import NonLocalLib.Application.H4FifthTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Uniqueness from the exact weak eigenfunction identities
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v d e : ℝ → E} {β a t : ℝ} {μ : ℕ → ℝ} {J : ℕ → E →L[ℝ] ℝ}

def Fractional (β : ℝ) (μ : ℕ → ℝ) (J : ℕ → E →L[ℝ] ℝ) (u d : ℝ → E) :=
  ∀ n t, 0 < t → J n (conv (kernel β) d t) = -μ n * J n (u t)

theorem characteristic (hβ : β < 1) (h : Time u d) (hf : Fractional β μ J u d)
    (n : ℕ) (ha : 0 < a) :
    (a^β + μ n) * J n (lap a u) = a^(β-1) * J n (u 0) := by
  have he := probe_eigen (J n) h.state.good
    (good_conv (kernel_good hβ) h.field) (hf n) ha
  rw [caputo_symbol h.state h.field h.derivative hβ _ ha,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at he
  linarith

-- claim: H4-t3-1@1
/-- Uniqueness from Green's identities alone, tested on a complete
Dirichlet system. The competing solutions need no presumed expansion
or membership in a strongly continuous generator domain. -/
theorem fractional (hβ : β < 1) (hμ : ∀ n, 0 ≤ μ n) (hJ : Separates J)
    (h : Time u d) (g : Time v e) (hf : Fractional β μ J u d)
    (hg : Fractional β μ J v e) (hz : u 0 = v 0) (ht : 0 < t) :
    u t = v t := by
  apply hJ
  intro n
  refine recover (J n) h.state g.state (fun a ha => ?_) ht
  apply mul_left_cancel₀ (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos ha β) (hμ n)).ne'
  rw [characteristic hβ h hf n ha,characteristic hβ g hg n ha,hz]

#print axioms fractional

end Unique

end NonLocalLib.Application.H4.Fifth
