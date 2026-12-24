module

public import NonLocalLib.Kernel.BoundaryQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Metric Set NonLocalLib.Kernel.BoundaryHolder NonLocalLib.Kernel.HolderExtension

namespace NonLocalLib.Application.F9

/-- A choice independent of the solution and source size. -/
def boundaryExponent (s η : ℝ) : ℝ := min (min s (1-s) / 2) (η / 2)

-- claim: F9-t1-2@1
/-- Theorem 1.2, final boundary estimate and extension. Given zero boundary values,
the numerator estimate of Proposition 1.1 and boundary oscillation of the form in
Proposition 3.5, derive the interior quotient estimate and extend u/δ^s to the
closure with a positive Hölder exponent below min(s,1−s). The bounds are linear
in K, representing the source norm. The PDE arguments that produce the two
input estimates on a C¹,¹ domain are separate. -/
theorem boundaryRegularity {X : Type*} [MetricSpace X] [ProperSpace X]
    {Ω : Set X} {u : X → ℝ} {s η A B K : ℝ}
    (ho : IsOpen Ω) (hΩ : Ω.Nonempty) (hne : (frontier Ω).Nonempty)
    (hs : s ∈ Ioo 0 1) (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hz : ∀ z ∈ frontier Ω, u z = 0)
    (hu : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u x - u y| ≤ (A*K) * dist x y ^ s)
    (hb : ∀ z ∈ frontier Ω, ∀ ρ : ℝ, 0 < ρ →
      ∀ x ∈ Ω, ∀ y ∈ Ω, dist x z < ρ → dist y z < ρ →
        |quotient Ω s u x - quotient Ω s u y| ≤ (B*K) * ρ ^ η) :
    boundaryExponent s η ∈ Ioo 0 (min s (1-s)) ∧
      ∃ F : X → ℝ, EqOn F (quotient Ω s u) Ω ∧ Continuous F ∧
        (∀ x ∈ closure Ω, |F x| ≤ (2*A + B) * K) ∧
        ∀ x y, |F x - F y| ≤ (2*A + B) * K * (2 + (4:ℝ) ^ η) *
          dist x y ^ (boundaryExponent s η) := by
  have h := quotient_estimates ho hne ⟨hs.1, hs.2.le⟩ (mul_nonneg hA hK)
    (mul_nonneg hB hK) hz hu hb
  rw [show 2 * (A*K) + B*K = (2*A+B)*K by ring] at h
  have hmin := lt_min hs.1 (sub_pos.mpr hs.2)
  have ha : 0 < boundaryExponent s η := lt_min (half_pos hmin) (half_pos hη)
  have hat : boundaryExponent s η < min s (1-s) :=
    (min_le_left _ _).trans_lt (half_lt_self hmin)
  have has : boundaryExponent s η ≤ s - (1/2)*s :=
    (min_le_left _ _).trans (by linarith [min_le_left s (1-s)])
  have hae : boundaryExponent s η ≤ (1/2)*η :=
    (min_le_right _ _).trans (by linarith)
  have hh := h.holder hne (by positivity) hs.1.le ⟨by norm_num, by norm_num⟩ ha has hae
  have ha1 := ((hat.trans_le (min_le_left _ _)).trans hs.2).le
  exact ⟨⟨ha, hat⟩, _, extend hΩ ⟨ha, ha1⟩ (by positivity) h.bound hh⟩

#print axioms boundaryRegularity

end NonLocalLib.Application.F9
