module

public import NonLocalLib.Application.N16GainIntrinsic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · The smooth-boundary regularity theorem

We use the restriction convention for data (including negative orders)
and the integral definition (2.3) for the quadratic form. The argument
uses finite sums of inward translations of cutoffs. A uniform bound
and a nonnegative limit argument recover the full subcritical exponent.
No smoothness of the solution beyond its initial energy class is assumed.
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

-- claim: N16-t2-2@1
/-- Theorem 2.2 (arXiv:1610.05558v2, p. 5). For a bounded smooth
domain and an H^r datum, the solution of the zero-exterior problem
(2.2) gains exactly s+r derivatives below the threshold. At and above
the threshold every positive loss is allowed. The target includes the
intrinsic double integrals on Ω and the weak derivatives of order one
whenever they are required. -/
theorem regularity (hs : 0 < s) (hl : s < 1) (hr : -s ≤ r)
    (hd : Smooth Ω) (hf : Datum Ω s r ℓ) (hu : Weak Ω s ℓ u) :
    (s+r < 1/2 → SobolevOn Ω (2*s+r) u) ∧
    (1/2 ≤ s+r → ∀ ε : ℝ, 0 < ε → SobolevOn Ω (s+1/2-ε) u) := by
  obtain ⟨hlow,hhigh⟩ := hu.extension hs hl hr hd hf
  have hb := hu.1.basic hd.bounded
  constructor
  · intro h
    exact (hlow h).intrinsic (by linarith) hb hd.bounded hu.1.supp
  intro h ε hε
  exact (hhigh h ε hε).intrinsic (by linarith) hb hd.bounded hu.1.supp

/-- Direct specialization with the actual integral over Ω for L² data
admitting an H^r extension. -/
theorem regularity_integral (hs : 0 < s) (hl : s < 1) (hr : -s ≤ r)
    (hd : Smooth Ω) (hf : Restriction Ω r f) (hu : Tilde Ω s u)
    (he : ∀ w, Tilde Ω s w → normalization n s / 2 * form s u w = ∫ x in Ω, f x * w x) :
    (s+r < 1/2 → SobolevOn Ω (2*s+r) u) ∧
    (1/2 ≤ s+r → ∀ ε : ℝ, 0 < ε → SobolevOn Ω (s+1/2-ε) u) :=
  regularity hs hl hr hd (hf.datum hd s) ⟨hu,he⟩

#print axioms regularity
#print axioms regularity_integral

end NonLocalLib.Application.N16.Gain
