module

public import NonLocalLib.Application.N16GainDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Polarization of the double integral in (2.3)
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

theorem polar {α : Type*} [MeasurableSpace α] {μ : Measure α} {L M N J : α → ℝ}
    (hl : Integrable L μ) (hm : Integrable M μ) (hn : Integrable N μ)
    (he : ∀ x, J x = (L x - M x - N x)/2) :
    Integrable J μ ∧ (∫ x, J x ∂μ) = ((∫ x, L x ∂μ) - (∫ x, M x ∂μ) - (∫ x, N x ∂μ))/2 := by
  rw [funext he]
  refine ⟨((hl.sub hm).sub hn).div_const _,?_⟩
  rw [integral_div,integral_sub (show Integrable (fun x => L x-M x) μ from hl.sub hm) hn,integral_sub hl hm]

theorem pair_add (z w : ℂ) :
    pair (z+w) (z+w) = pair z z + pair w w + 2*pair z w := by
  simp [pair,Complex.mul_re]
  ring

theorem energy_polar (hs : 0 ≤ s) (hu : Reg s U) (hv : Reg s V) :
    energy s U V = (energy s (U+V) (U+V) - energy s U U - energy s V V)/2 := by
  have h := hu.add hv
  unfold energy
  refine (polar (energy_int hs h h) (energy_int hs hu hu) (energy_int hs hv hv)
    (J := fun x => P s x * pair (U x) (V x)) ?_).2
  intro x
  rw [Pi.add_apply,pair_add]
  ring

variable [NeZero n]

theorem form_polar (hs : 0 < s) (hl : s < 1) (hu : Basic u) (hw : Basic w)
    (hu' : H s u) (hw' : H s w) :
    Integrable (slab s u w) μ₂ ∧
    form s u w = (form s (u+w) (u+w) - form s u u - form s w w)/2 := by
  have hi := (gagliardo_iff hs hl (hu.add hw)).mpr (H.add hu hw hu' hw')
  apply polar hi ((gagliardo_iff hs hl hu).mpr hu') ((gagliardo_iff hs hl hw).mpr hw')
  intro p
  simp only [slab, Pi.add_apply]
  ring

theorem form_energy (hs : 0 < s) (hl : s < 1) (hu : Basic u) (hw : Basic w)
    (hu' : H s u) (hw' : H s w) :
    form s u w = conversion n s * energy s (hat u) (hat w) := by
  rw [(form_polar hs hl hu hw hu' hw').2,
    form_diag hs hl (hu.add hw) (H.add hu hw hu' hw'), form_diag hs hl hu hu',
    form_diag hs hl hw hw',energy_polar hs.le hu' hw',hat_add hu hw]
  ring

#print axioms form_energy

end NonLocalLib.Application.N16.Gain
