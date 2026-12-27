module

public import NonLocalLib.Application.N16GainTranslations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Exact local gain from supported test functions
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

/-- Weak equation after the Fourier change of variables. The test family still
consists of real functions in the energy space supported in the given set. -/
structure SpectralWeak (K : Set X) (s c : ℝ) (F : X → ℂ) (u : X → ℝ) : Prop where
  basic : Basic u
  space : H s u
  supp : Supported K u
  eqn : ∀ w : X → ℝ, Basic w → H s w → Supported K w →
    energy s (hat u) (hat w) = c * load F (hat w)

theorem SpectralWeak.localized_direction (hs : 0 < s) (hl : s < 1)
    (ha : 0 < σ) (hb : σ < 1/2) (hc : 0 < c) (hf : Reg (σ-s) F)
    (hu : SpectralWeak K s c F u) (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hv : ‖v‖ ≤ 1) (hin : Inward K (g*u) v) : Direction s σ v (hat (g*u)) := by
  have hw := hu.basic.mul hd.continuous hk
  have hw' := H.mul hs hl hu.basic hu.space hd hk
  have he := hat_mul hu.basic hd hk
  let test (N : ℕ) := g * steps σ (g*u) N v
  have ht (N : ℕ) : Basic (test N) := (hw.steps σ N v).mul hd.continuous hk
  have ht' (N : ℕ) : H s (test N) := by
    apply H.mul hs hl (hw.steps σ N v) _ hd hk
    rw [H,hat_steps hw]
    exact trial_reg hw' _ _ _
  have hts (N : ℕ) : Supported K (test N) := (hin.steps (hu.supp.mul g) σ N).mul g
  have het (N : ℕ) : hat (test N) = conv (hat g) (trial σ v N (conv (hat g) (hat u))) := by
    unfold test
    rw [hat_mul (hw.steps σ N v) hd hk,hat_steps hw,he]
  rw [he]
  unfold H at hw'
  rw [he] at hw'
  apply shifted_estimate hs hl ha hb (hat_mask hd hk) hu.space hw' hv hc hf
  · intro N
    rw [← het]
    exact (ht N).continuous.measurable
  intro N
  rw [← het]
  exact hu.eqn _ (ht N) (ht' N) (hts N)

theorem SpectralWeak.on_patch (hs : 0 < s) (hl : s < 1)
    (ha : 0 < σ) (hb : σ < 1/2) (hc : 0 < c) (hf : Reg (σ-s) F)
    (hu : SpectralWeak K s c F u) (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hg : Function.support g ⊆ S) (h : Fits K S) : H (s+σ) (g*u) := by
  obtain ⟨D,ho,hne,hD⟩ := h
  have hw := H.mul hs hl hu.basic hu.space hd hk
  apply radial_reg hs ha hb hw
  apply directions ha hb (Reg.meas hw) ho hne
  intro v hv
  exact localized_direction hs hl ha hb hc hf hu hd hk (hD _ hv).1
    (fits_support hu.supp hg (hD _ hv).2)

#print axioms SpectralWeak.on_patch

end NonLocalLib.Application.N16.Gain
