module

public import NonLocalLib.Application.C7InteriorSobolev
public import NonLocalLib.Application.C7InteriorSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Interior regularity of the system with a double cone of interactions

Source: arXiv:1805.08817v1, Definitions 2.1 and 2.4, pp. 5 and 7,
the cone on p. 9, (3.1)–(3.2) and Theorem 3.1 on p. 17.
The uniform bound is proved by a paired commutator estimate and testing
against truncated second differences. The argument uses the earlier
fractional Korn theorem, Fourier shifts from C9 and the isotropic symbol
from E6. The new estimate concerns the interior only.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C9 C9.Dirichlet E6Continue.Spectral

variable {n : ℕ} {s b : ℝ}
local notation "X" => C9.Space n


open scoped ContDiff
open C7Tripods

-- claim: C7-result-6@1
/-- Theorem 3.1. Every interior cutoff belongs to H^(2s) with the stated
homogeneous estimate. We work on ℝⁿ with the L² Fourier transform component
by component. r=0 encodes infinite interaction radius, r>0 a finite one.
Testing uses exterior-zero L² fields with finite projected energy.
No regularity of the boundary and no uniqueness premise are needed. -/
theorem interior_regular [NeZero n] {Ω Λ : Set (C9.Space n)} {a r : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hs : 0 < s) (hl : s < 1) (hr : 0 ≤ r)
    (hΛ : Cone Λ) (he : ∀ z, -z ∈ Λ ↔ z ∈ Λ)
    (m : X → ℝ) (hm : Measurable m) (hev : ∀ z, m (-z) = m z)
    (ha : 0 < a) (hb : 0 < b) (H : ∀ z, a ≤ m z ∧ m z ≤ b)
    (η : X → ℝ) (hd : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hη : tsupport η ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ f u : VectorField n, Dirichlet Ω (coneKernel s r Λ m) f u →
      ∃ v : VectorField n, (∀ᵐ x : X, v x = η x • u x) ∧
        InSobolev (2*s) v ∧ Integrable (energyDensity (2*s) v) ∧
        seminorm (2*s) v ≤ C * ‖f‖ := by
  have K := cone_law hs hl hr hΛ he m hm hev ha hb H
  obtain ⟨C,hC,F⟩ := regularity K hΩ hd hk hη
  exact ⟨C,hC,fun f u hu => F f u (K.solves hu)⟩

#print axioms interior_regular

end NonLocalLib.Application.C7.Interior
