module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierPacking
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · why a uniform interior ball at each scale gives the required mass
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {Ω : Set (Vec d)} {M a : ℝ} {μ : Measure (Vec d)}

def InteriorBalls (Ω : Set (Vec d)) (κ : ℝ) :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x ∈ Ω,
    ∃ y, ball y (κ*h/2) ⊆ Ω ∩ ball x (h/8)

theorem thick [NeZero d] [IsProbabilityMeasure (Debias.law f)] {κ : ℝ}
    (hc : 0 < κ) (hi : InteriorBalls Ω κ)
    (hb : 0 < b) (hl : ∀ᵐ y ∂volume.restrict Ω, b ≤ f y) :
    ∃ a > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → Thick (Debias.law f) Ω a h := by
  have hf := Barrier.mass_pos (E := Vec d) hb
  have hr : ∀ᵐ y ∂volume.restrict Ω, ENNReal.ofReal b ≤ ENNReal.ofReal (f y) :=
    hl.mono fun _ h => ENNReal.ofReal_le_ofReal h
  refine ⟨4*Barrier.mass (Vec d) b*κ^d,by positivity,?_⟩
  intro h hh hh' x hx
  obtain ⟨y,hy⟩ := hi h hh hh' x hx
  have he := Barrier.mass_lower (μ := Debias.law f) rfl hb hr
    (by positivity : 0 < κ*h) (hy.trans inter_subset_left)
  rw [finrank_euclideanSpace_fin,mul_pow,← mul_assoc] at he
  exact he.trans (measureReal_mono (hy.trans inter_subset_right) (measure_ne_top _ _))

end NonLocalLib.Application.G8.PowerBarrier
