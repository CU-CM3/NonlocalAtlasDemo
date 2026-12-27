module

public import NonLocalLib.Application.E5ParabolicIterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous spatial oscillation at any two time layers in a cylinder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

variable (hd : Reduction μ q ε δ)

variable (hc : Plan μ c K p q (leftMass μ p) κ ε)
    (hw : Cutoffs μ c K) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hu : Track μ p c h U V)

def Narrow (μ : Measure E) (z : E) (R L : ℝ) (u v : E → ℝ) : Prop :=
  ∃ S : Set E, (∀ᵐ x ∂μ, x ∈ S) ∧
    ∀ x ∈ S, x ∈ ball z R → ∀ y ∈ S, y ∈ ball z R → dist (u x) (v y) ≤ L

include hd hc hw hr hh hA hu

theorem discrete_oscillation (ht : span p A κ R ≤ t) (hf : h ≤ interval p A κ R n/4)
    (hV : ∀ i, ∀ᵐ x ∂μ, V i x ∈ Icc (0:ℝ) A)
    (hi : i*h ∈ Icc (t-interval p A κ R n) t)
    (hl : l₀*h ∈ Icc (t-interval p A κ R n) t) :
    Narrow μ z (radius R n) ((1-δ)^n*A) (V i) (V l₀) := by
  obtain ⟨b,_,hT,hC⟩ := iterate (z:=z) hd hc hw hr hh hA hu ht hf hV
  have hi' := (hC i ⟨(sub_le_sub_left hT.1 _).trans hi.1,hi.2⟩).inside
  have hl' := (hC l₀ ⟨(sub_le_sub_left hT.1 _).trans hl.1,hl.2⟩).inside
  refine ⟨{x | (x ∈ ball z (radius R n) → V i x ∈ Icc (b-(1-δ)^n*A) b) ∧
    (x ∈ ball z (radius R n) → V l₀ x ∈ Icc (b-(1-δ)^n*A) b)},hi'.and hl',?_⟩
  intro x hx hx' y hy hy'
  have h₁ := hx.1 hx'
  have h₂ := hy.2 hy'
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

#print axioms discrete_oscillation

end NonLocalLib.Application.E5Parabolic
