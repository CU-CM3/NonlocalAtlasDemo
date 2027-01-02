module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierResult
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · the ambient probability law and compactly supported radial profile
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

theorem support {U : ℝ} (ho : IsOpen Ω) (hF : 0 ≤ U)
    (hu : ∀ x ∈ Ω, f x ≤ U) (hout : ∀ x ∉ Ω, f x = 0) :
    Debias.law f Ωᶜ = 0 ∧ ∀ᵐ y ∂volume, f y ≤ U := by
  constructor
  · rw [Debias.law,withDensity_apply _ ho.measurableSet.compl]
    apply setLIntegral_eq_zero ho.measurableSet.compl
    intro x hx
    change ENNReal.ofReal (f x) = 0
    rw [hout x hx,ENNReal.ofReal_zero]
  · apply ae_of_all
    intro x
    by_cases hx : x ∈ Ω
    · exact hu x hx
    · rw [hout x hx]
      exact hF

theorem radial_profile (hη : Voids.Profile η) (hm : Measurable η) (h2 : η 2 = 0) :
    Radial η (η 0) := by
  have hc (r : ℝ) (hr : 2 ≤ r) : η r = 0 := by
    rcases hr.eq_or_lt with eq|lt
    · rw [← eq,h2]
    · exact hη.vanishes _ lt
  refine ⟨zero_lt_one.trans_le (hη.near 0 ⟨le_rfl,zero_le_one⟩),hm,?_,hc⟩
  intro r hr
  refine ⟨?_,hη.mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr⟩
  have h := hη.mono (mem_Ici.mpr hr) (mem_Ici.mpr (by linarith : 0 ≤ r+2))
    (by linarith)
  rwa [hc _ (by linarith)] at h

end NonLocalLib.Application.G8.PowerBarrier
