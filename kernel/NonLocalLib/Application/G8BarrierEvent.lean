module

public import NonLocalLib.Application.G8BarrierDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A joint good event for the label ball and all graph degrees
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {n : ℕ} {S : Set E} {t b : ℝ}

variable [MetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    {c r A : ℝ} {d : ℕ} {o : E}

def regular (z : ℕ → E) (n d : ℕ) (o : E) (r A c : ℝ) : Prop :=
  sparse z n d r A ∧ c*n*r^d ≤ hits z n (ball o (r/2))

omit [SecondCountableTopology E] in
theorem thin (h : Sample P μ Z) (n : ℕ)
    (hc : 4*c*r^d ≤ μ.real (ball o (r/2))) :
    P.real {ω | hits (fun j => Z j ω) n (ball o (r/2)) < c*n*r^d} ≤
      exp (-(c*n*r^d)) := by
  have hl : c*n*r^d ≤ n * μ.real (ball o (r/2)) / 4 := by
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n)]
  apply le_trans _ ((lower_tail h n (measurableSet_ball (x := o) (ε := r/2))).trans _)
  · exact measureReal_mono (fun _ hω => le_trans (le_of_lt hω) hl) (measure_ne_top _ _)
  exact exp_le_exp.mpr (neg_le_neg hl)

theorem exception (h : Sample P μ Z) (ha : Growth μ d A) (hp : 0 < A)
    (hr : 0 < r) (hn : 1 ≤ n*r^d) (hc : 4*c*r^d ≤ μ.real (ball o (r/2))) :
    P.real {ω | ¬ regular (fun i => Z i ω) n d o r A c} ≤
      n * exp (-(n*r^d)) + exp (-(c*n*r^d)) := by
  let U := {ω | ¬ sparse (fun i => Z i ω) n d r A}
  let V := {ω | hits (fun j => Z j ω) n (ball o (r/2)) < c*n*r^d}
  apply le_trans (b := P.real (U ∪ V))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    by_cases hh : ω ∈ U
    · exact Or.inl hh
    right
    exact lt_of_not_ge fun hv => hω ⟨not_not.mp hh,hv⟩
  exact (measureReal_union_le U V).trans
    (add_le_add (sparse_exception h ha hp hr hn) (thin h n hc))

end NonLocalLib.Application.G8.Barrier
