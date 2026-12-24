module

public import NonLocalLib.Application.N15Regularity
public import NonLocalLib.Application.N15LocalCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace NonLocalLib.Application.N15.Fractional
open NonLocalLib.Application.N15.Shell

variable {n : ℕ} {s ε C R : ℝ} {Ω : Set (Space n)} {u v f : Space n → ℝ}
    {W : Set (Space n → ℝ)} {δ : Space n → ℝ} {g : Space n → ℝ → ℝ}


variable {ι : Type*} [Fintype ι] {w : Space n → ℝ} {D : Space n → Space n}
    {h L β : ℝ}

/-- Use (3.12) at the threshold and the angular hypotheses elsewhere. -/
structure Uniform (Ω : Set (Space n)) (u : Space n → ℝ) (D : Space n → Space n)
    (δ : Space n → ℝ) (g : Space n → ℝ → ℝ) (s ε C R β cost : ℝ) : Prop where
  lo : s < 1/2 →
    Polar (volume.restrict Ω) (localPairs Ω) δ (density (s+1/2-ε) u u)
      (profile δ (s+1/2-ε) 0 g) ε C R ∧
    Holder g δ C (-1) (2*s+1) 0 (2*s) (volume.restrict Ω) ∧
    cost ≤ ∫ z, density (s+1/2-ε) u u z ∂localPairs Ω
  middle : s = 1/2 → cost ≤ (2*√(C*R)/ε)^2
  hi : 1/2 < s →
    0 < β ∧ 2*ε ≤ s-1/2 ∧
    Polar (volume.restrict Ω) (localPairs Ω) δ
      (weightedDensity δ D (s-1/2-ε) 0)
      (profile δ (s-1/2-ε) 0 g) ε C R ∧
    Holder g δ C (-2*(β+s)) (2*(β+2*s-1)) (2*s-2) 0 (volume.restrict Ω) ∧
    cost ≤ ∫ z, weightedDensity δ D (s-1/2-ε) 0 z ∂localPairs Ω

def factor (s C R : ℝ) :=
  if 1/2 < s then 2*√(C*R)/√(s-1/2) else 2*√(C*R)
def loss (s H : ℝ) := if 1/2 < s then √H else H

lemma rateCost {cost : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (small : ε ≤ 1/4)
    (U : Uniform Ω u D δ g s ε C R β cost) :
    cost ≤ (factor s C R * loss s ε⁻¹)^2 := by
  rw [factor,loss]
  split
  · rename_i up
    obtain ⟨b,r,h,e,c⟩ := U.hi up
    have j := gain h he (sub_pos.mpr up)
      (by linarith : s-1/2 ≤ 2*β+2*s-1+2*ε) (by linarith : s-1/2 ≤ 2*s-1-2*ε)
      e (by unfold exponent; ring) (by ring) (by unfold exponent; ring) (by ring)
    apply (c.trans (sqrt_le_iff.mp j.2).2).trans_eq
    rw [sqrt_mul (sub_nonneg.mpr up.le),sqrt_inv]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rename_i le
    rw [← div_eq_mul_inv]
    rcases (not_lt.mp le).eq_or_lt with mid|lowcase
    · exact U.middle mid
    obtain ⟨p,g',cost'⟩ := U.lo lowcase
    exact cost'.trans (sqrt_le_iff.mp (low ⟨hs.1,lowcase⟩ he small p g').2.2).2

-- claim: N15-result-4@2
/-- Localize on a conforming grid and balance the power against
the regularity loss. Only the endpoint uses an input norm rate. -/
theorem uniform_rate (hs : s ∈ Ioo (0:ℝ) 1)
    (hu : Exact Ω s f u) (hv : Discrete Ω s f v W) (hw : w ∈ W)
    (hh : 0 < h) (small : h < 1) (choice : ε = |log h|⁻¹) (limit : ε ≤ 1/4)
    (P : Localized Ω s u w (fun _ : ι => h^(1/2-ε)) L)
    (U : Uniform Ω u D δ g s ε C R β (∑ i, P.Q i)) :
    energyNorm Ω s (u-v) ≤ L * factor s C R * exp 1 * √h * loss s |log h| := by
  have neg := log_neg hh small
  have he : 0 < ε := by rw [choice]; exact inv_pos.mpr (abs_pos.mpr neg.ne)
  have k : 0 ≤ factor s C R := by unfold factor; split <;> positivity
  have r : 0 ≤ loss s ε⁻¹ := by unfold loss; split <;> positivity
  have m : h^(1/2-ε) = √h * exp 1 := by
    rw [choice,abs_of_neg neg,inv_neg,sub_neg_eq_add,Real.rpow_add hh,
      Real.rpow_inv_log hh small.ne,Real.sqrt_eq_rpow]
  apply (local_sum hs hu hv hw P (fun _ => le_rfl) (by positivity : 0 ≤ h^(1/2-ε))
    (mul_nonneg k r) (rateCost hs he limit U)).trans_eq
  rw [m,choice,inv_inv]
  ring

#print axioms uniform_rate
end NonLocalLib.Application.N15.Fractional
