module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseStable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Returning from the bounded inverse to the arsinh equation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

/-- Riesz coordinates for a density x and its pressure p. -/
def Pair (J : X →L[ℝ] H) (x p : X) (g : H) :=
  J.adjoint g = x ∧ ∀ᵐ z ∂(volume : Measure ℝ), J p z = arsinh (g z)

/-- A continuous trajectory in the energy dual. Its velocity is the
negative pressure in Riesz coordinates. Both the density and pressure
are square integrable in time with their respective space norms. -/
def Solution (J : X →L[ℝ] H) (T : ℝ) (x : X) (u : ℝ → X) :=
  u 0 = x ∧ ∃ (v : ℝ → X) (U : Paths T H), Ascending.Path T u v ∧
    MemLp v 2 (clock T) ∧ ∀ᵐ t ∂clock T, Pair J (u t) (-v t) (U t)

theorem filled (hp : p ∈ bounded k J) :
    Pair J (law k J p) p (fill k (J p)) := by
  refine ⟨rfl,?_⟩
  filter_upwards [hp,fill_ae k (J p)] with z hz he
  rw [he,truncate,clip_eq hz,Real.arsinh_sinh]

theorem Pair.initial (h : Pair J x p g) (hp : p ∈ bounded k J) : law k J p = x := by
  have hf : fill k (J p) = g := by
    apply Lp.ext
    filter_upwards [hp,fill_ae k (J p),h.2] with z hz he h'
    rw [he,truncate,clip_eq hz,h',Real.sinh_arsinh]
  rw [law,hf,h.1]

theorem evolve (hj : Realizes α c J) (ht : 0 < T) (hp : p ∈ bounded k J)
    (h : Pair J x p g) :
    ∃ u, Solution J T x u ∧ ∀ t ∈ Icc 0 T, ‖u t-x‖ ≤ T*‖p‖ := by
  obtain ⟨_,hl⟩ := law_lip k J
  obtain ⟨u,v,hu,hv,hi,he,hb⟩ := Paths.evolution_on ht (law_mono k J) hl
    (law_zero k J) (closed k J) (interval k J) (stable hj k) hp
  rw [h.initial hp] at hu hb
  let V : Paths T X := hi.neg.toLp _
  let W := lift T J V
  have hL : LipschitzWith (factor k) (fill k) := (lip k).lipschitzWith_compLp (zero k)
  have h₀ : fill k 0 = 0 := (lip k).compLp_zero (zero k)
  let U : Paths T H := hL.compLp h₀ W
  refine ⟨u,⟨hu,v,U,hv,hi,?_⟩,hb⟩
  have ha : ∀ᵐ t ∂clock T, V t = -v t := hi.neg.coeFn_toLp
  have hc : ∀ᵐ t ∂clock T, W t = J (V t) := lift_ae J V
  have hd : ∀ᵐ t ∂clock T, U t = fill k (W t) := hL.coeFn_compLp h₀ W
  filter_upwards [he,ha,hc,hd] with t h₁ h₂ h₃ h₄
  rw [h₄,h₃,h₂,← h₁.2]
  exact filled h₁.1

#print axioms evolve

end NonLocalLib.Application.E8.Pulse
