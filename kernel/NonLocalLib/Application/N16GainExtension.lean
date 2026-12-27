module

public import NonLocalLib.Application.N16GainPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Regularity of the zero extension for weak data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

variable {u w f φ ψ : C9.Space n → ℝ}
open E6Continue.Spectral

variable {K S T : Set (C9.Space n)}

open C7Weighted

variable {ℓ : (C9.Space n → ℝ) → ℝ}

open C9.Dirichlet (Field trans)

variable [NeZero n]

theorem Datum.finite (hs : 0 < s) (hl : s < 1) (hr : -s ≤ r)
    (hΩ : Bornology.IsBounded Ω) (hf : Datum Ω s r ℓ) :
    ∃ F : X → ℂ, Reg r F ∧ ∀ w, Tilde Ω s w →
      Integrable (fun ξ => pair (F ξ) (hat w ξ)) ∧ ℓ w = load F (hat w) := by
  obtain ⟨F,hf,h⟩ := hf
  refine ⟨F,hf,?_⟩
  intro w hw
  exact ⟨load_integrable hr hf ((gagliardo_iff hs hl (hw.basic hΩ)).mp hw.finite), h w hw⟩

/-- The two ranges already hold globally for the zero extension. -/
theorem Weak.extension (hs : 0 < s) (hl : s < 1) (hr : -s ≤ r)
    (hd : Smooth Ω) (hf : Datum Ω s r ℓ) (hu : Weak Ω s ℓ u) :
    (s+r < 1/2 → H (2*s+r) u) ∧
    (1/2 ≤ s+r → ∀ ε : ℝ, 0 < ε → H (s+1/2-ε) u) := by
  obtain ⟨G,hG,hg⟩ := hf.finite hs hl hr hd.bounded
  obtain ⟨c,hc,F,hF,he⟩ := hu.spectral hs hl hd.bounded
    (show Datum Ω s r ℓ from ⟨G,hG,fun w hw => (hg w hw).2⟩)
  exact he.regularity hs hl hc hF hd.bounded hd.boundary

#print axioms Weak.extension

end NonLocalLib.Application.N16.Gain
