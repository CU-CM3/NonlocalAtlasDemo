module

public import NonLocalLib.Application.E7FifthOrbit41
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import NonLocalLib.Application.E7Entropy
/-!
# E7 · A scalar test class for smooth regularizations

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
Use arbitrary C¹ scalar functions on the solution range. The two
successive derivatives are kept explicit to evaluate the entropy
law at vacuum without a formal cancellation at μ = 0.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

structure Law (B : ℝ) (H h g : ℝ → ℝ) : Prop where
  zero : H 0 = 0
  first : ∀ x ∈ Icc (0:ℝ) B, HasDerivAt H (h x) x
  second : ∀ x ∈ Icc (0:ℝ) B, HasDerivAt h (g x) x
  cont : ContinuousOn g (Icc (0:ℝ) B)
  meas : Measurable h

def correction (μ : ℝ) (H h : ℝ → ℝ) (x : ℝ) := (x+μ)*h x-H x

theorem Law.hcont (hh : Law B H h g) : ContinuousOn h (Icc (0:ℝ) B) :=
  fun x hx => (hh.second x hx).continuousAt.continuousWithinAt

theorem Law.control (hh : Law B H h g) :
    ∃ K ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) B, ‖h x‖ ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.hcont
  exact ⟨max K 0,le_max_right _ _,fun x hx => (hK x hx).trans (le_max_left _ _)⟩

theorem Law.derivative (hh : Law B H h g) (μ : ℝ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) B) :
    HasDerivAt (correction μ H h) ((x+μ)*g x) x := by
  have h' := (((hasDerivAt_id' x).add_const μ).mul (hh.second x hx)).sub
    (hh.first x hx)
  rw [one_mul,add_sub_cancel_left] at h'
  exact h'

theorem Law.monotone (hh : Law B H h g) (hm : 0 < μ)
    (hg : ∀ x ∈ Icc (0:ℝ) B, 0 ≤ g x) :
    MonotoneOn (correction μ H h) (Icc (0:ℝ) B) := by
  have hd := hh.derivative μ
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  rw [(hd x hx').deriv]
  exact mul_nonneg (add_nonneg hx'.1 hm.le) (hg _ hx')

theorem linear (B : ℝ) : Law B id (fun _ => 1) (fun _ => 0) :=
  ⟨rfl,fun x _ => hasDerivAt_id x,fun x _ => hasDerivAt_const x _,continuousOn_const,
    measurable_const⟩

def slope (μ x : ℝ) := 1+log (x+μ)

def mobility (μ x : ℝ) := 1/(x+μ)

theorem regular (B : ℝ) (hm : 0 < μ) : Law B (entropy μ) (slope μ) (mobility μ) := by
  refine ⟨by rw [(mobilities hm (le_refl 0)).1]; simp,fun x hx => (mobilities hm hx.1).2.1,
    fun x hx => (mobilities hm hx.1).2.2.1,?_,?_⟩
  · exact continuousOn_const.div (continuousOn_id.add continuousOn_const)
      (fun x hx => (add_pos_of_nonneg_of_pos hx.1 hm).ne')
  exact measurable_const.add ((measurable_id.add measurable_const).log)

theorem correction_regular {x : ℝ} (hm : 0 < μ) (hx : 0 ≤ x) :
    correction μ (entropy μ) (slope μ) x = x + (μ + μ*log μ) := by
  rw [correction,slope,(mobilities hm hx).1,
    show 1+x/μ = (x+μ)/μ by field_simp; ring,
    Real.log_div (add_pos_of_nonneg_of_pos hx hm).ne' hm.ne']
  ring

end Entropy

end NonLocalLib.Application.E7Fifth
