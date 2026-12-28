module

public import NonLocalLib.Application.H4FifthRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Infinite interval expansions with a continuous diffusion coefficient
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
open Real Modes
namespace Interval
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {f : ℕ → Icc a b → ℝ}

structure Expansion (a b : ℝ) (ρ : ℝ → ℝ) (μ : ℕ → ℝ) (f : ℕ → Icc a b → ℝ) : Prop where
  strict : a < b
  positive : ∀ z, 0 < ρ z
  cont : Continuous ρ
  data : Data μ f
  eigen : ∀ n, ∃ p, System a b ρ
    (fun z => f n (projIcc a b strict.le z))
    (fun z => -μ n * f n (projIcc a b strict.le z)) p

namespace Expansion

variable (d : Expansion a b ρ μ f)

def view (d : Expansion a b ρ μ f) : ℝ → Icc a b := projIcc a b d.strict.le

theorem view_cont : Continuous d.view := continuous_projIcc

theorem build {x y : Icc a b → V} (hy : Continuous y) {c : ℕ → ℝ}
    (hx : ∀ n z, x z n = c n * f n z)
    (he : ∀ n z, y z n = -μ n * x z n) :
    ClassicalOn a b ρ (fun z => total (x (d.view z))) (fun z => total (y (d.view z))) := by
  apply classical (x:=fun z => x (d.view z)) (y:=fun z => y (d.view z))
    d.strict d.cont d.positive (hy.comp d.view_cont)
  intro n
  obtain ⟨p,hp⟩ := d.eigen n
  refine ⟨fun z => c n * p z,?_⟩
  have hu : (fun z => x (d.view z) n) = fun z => c n * f n (d.view z) :=
    funext fun z => hx n _
  have hv : (fun z => y (d.view z) n) = fun z => c n * (-μ n * f n (d.view z)) := by
    funext z
    rw [he n _,hx n _,mul_left_comm]
  rw [hu,hv]
  exact hp.scale (c n)

theorem boundary (hz : z = a ∨ z = b) (n : ℕ) : f n (d.view z) = 0 := by
  obtain ⟨p,hp⟩ := d.eigen n
  rcases hz with rfl|rfl
  · exact hp.left
  exact hp.right

#print axioms build

end Expansion
end Interval

end NonLocalLib.Application.H4.Fifth
