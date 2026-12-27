module

public import NonLocalLib.Application.N16GainBilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · From the physical weak equation (2.2) to the spectral equation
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

/-- Zero-exterior energy space in (2.2). Real measurable representatives
are chosen identically zero off the closed domain. -/
structure Tilde (Ω : Set X) (s : ℝ) (u : X → ℝ) : Prop where
  meas : Measurable u
  two : MemLp u 2 volume
  finite : Gagliardo s u
  supp : Supported (closure Ω) u

theorem Tilde.basic (hΩ : Bornology.IsBounded Ω) (hu : Tilde Ω s u) : Basic u := by
  refine ⟨hu.meas,?_,hu.two⟩
  have hi := (hu.two.locallyIntegrable (by norm_num)).integrableOn_isCompact
    hΩ.isCompact_closure
  apply ((integrable_indicator_iff isClosed_closure.measurableSet).mpr hi).congr
  filter_upwards with x
  by_cases hx : x ∈ closure Ω
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx,hu.supp x hx]

variable {ℓ : (C9.Space n → ℝ) → ℝ}

/-- The right hand side acts on the zero-exterior test space. This includes
the distributional interpretation of the pairing for a negative data order. -/
def Weak (Ω : Set X) (s : ℝ) (ℓ : (X → ℝ) → ℝ) (u : X → ℝ) : Prop :=
  Tilde Ω s u ∧ ∀ w, Tilde Ω s w → normalization n s / 2 * form s u w = ℓ w

/-- Restriction-space convention for the datum. An H^r extension represents
its action on the supported test space. No regularity of the solution occurs here. -/
def Datum (Ω : Set X) (s r : ℝ) (ℓ : (X → ℝ) → ℝ) : Prop :=
  ∃ F : X → ℂ, Reg r F ∧ ∀ w, Tilde Ω s w → ℓ w = load F (hat w)

theorem normalization_pos (n : ℕ) (hs : 0 < s) (hl : s < 1) : 0 < normalization n s := by
  have ha := Real.Gamma_pos_of_pos (by positivity : 0 < s+(n:ℝ)/2)
  have hb := Real.Gamma_pos_of_pos (by linarith : 0 < 1-s)
  unfold normalization
  positivity

variable [NeZero n]

theorem Weak.spectral (hs : 0 < s) (hl : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hf : Datum Ω s r ℓ) (hu : Weak Ω s ℓ u) :
    ∃ c : ℝ, 0 < c ∧ ∃ F : X → ℂ, Reg r F ∧ SpectralWeak (closure Ω) s c F u := by
  obtain ⟨F,hf,hF⟩ := hf
  have hp := normalization_pos n hs hl
  have hp' := conversion_pos n hs hl
  have hb := hu.1.basic hΩ
  have hh := (gagliardo_iff hs hl hb).mp hu.1.finite
  refine ⟨(normalization n s / 2 * conversion n s)⁻¹,by positivity,F,hf,
    hb,hh,hu.1.supp,?_⟩
  intro w hw hw' hw''
  have ht : Tilde Ω s w := ⟨hw.meas,hw.two,(gagliardo_iff hs hl hw).mpr hw',hw''⟩
  have he := hu.2 w ht
  rw [form_energy hs hl hb hw hh hw',hF w ht,← mul_assoc] at he
  rw [← he,inv_mul_cancel_left₀ (by positivity)]

#print axioms Weak.spectral

end NonLocalLib.Application.N16.Gain
