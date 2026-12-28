module

public import NonLocalLib.Application.H4FifthGreen
public import NonLocalLib.Application.H4FifthCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Continuous Sturm–Liouville modes and their ℓ¹ evolutions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {φ : ℕ → C(Icc a b,ℝ)}
    {ν : Measure (Icc a b)} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)}
    {g y : C(Icc a b,ℝ)}

structure Spectrum (a b : ℝ) (ρ : ℝ → ℝ) (μ : ℕ → ℝ)
    (φ : ℕ → C(Icc a b,ℝ)) : Prop where
  strict : a < b
  positive : ∀ z, 0 < ρ z
  cont : Continuous ρ
  eigen : ∀ n, ∃ p, System a b ρ
    (fun z => φ n (projIcc a b strict.le z))
    (fun z => -μ n * φ n (projIcc a b strict.le z)) p

namespace Spectrum

variable (s : Spectrum a b ρ μ φ) (h : Input B φ μ g y)
include s h

theorem expansion : Expansion a b ρ μ (contribution B φ g) := by
  refine ⟨s.strict,s.positive,s.cont,h.data,fun n => ?_⟩
  obtain ⟨p,hp⟩ := s.eigen n
  have hh := hp.scale (coefficient B n g)
  have he : (fun z => coefficient B n g * (-μ n * φ n (projIcc a b s.strict.le z))) =
      fun z => -μ n * contribution B φ g n (projIcc a b s.strict.le z) :=
    funext fun _ => mul_left_comm _ _ _
  rw [he] at hh
  exact ⟨_,hh⟩

theorem initial [ν.IsOpenPosMeasure] (H : Stable P U β) (z : ℝ) :
    (s.expansion h).solution P U 0 z = g (projIcc a b s.strict.le z) :=
  DFunLike.congr_fun (h.initial H) _

theorem initial_field [ν.IsOpenPosMeasure] (H : Stable P U β) (z : ℝ) :
    (s.expansion h).applied P U 0 z = y (projIcc a b s.strict.le z) :=
  DFunLike.congr_fun (h.applied_initial H) _

#print axioms expansion

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
