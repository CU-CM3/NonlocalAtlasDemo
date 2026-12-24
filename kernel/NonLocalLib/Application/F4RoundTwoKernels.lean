module

public import NonLocalLib.Application.F4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel NonLocalLib.Kernel.Pucci
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F4

variable {E : Type*} [NormedAddCommGroup E]

section
variable [NormedSpace ℝ E]

-- claim: F4-t13-1@1
/-- Theorem 13.1, p. 39. A uniform α-Hölder bound on order-β
difference quotients gains a full α in the sub-Lipschitz bootstrap.
At a fixed center x it suffices to compare x with x+h. Iterate the
second-difference recurrence backwards from the first macroscopic
scale. Obtaining the estimate by localization and the later derivative
bootstrap remain separate. -/
theorem differenceGain (u : E → ℝ) (x : E) {α β B H : ℝ}
    (ha : 0 < α) (hb : 0 ≤ β) (hγ : β+α < 1)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hu : ∀ x, |u x| ≤ B)
    (hQ : ∀ h : E, 0 < ‖h‖ → ‖h‖ < 1 →
      |(u (x+h+h) - u (x+h)) / ‖h‖^β - (u (x+h) - u x) / ‖h‖^β| ≤ H * ‖h‖^α)
    (h : E) :
    |u (x+h) - u x| ≤ (2*B + H / (2 - 2^(β+α))) * ‖h‖^(β+α) := by
  let γ := β+α
  let K := 2*B + H/(2-2^γ)
  have hg : 0 < γ := by unfold γ; linarith
  have hs : (2:ℝ)^γ < 2 :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hγ).trans_eq (Real.rpow_one 2)
  have hs' := sub_pos.mpr hs
  have hk : 0 ≤ K := by unfold K; positivity
  have hK : K * 2^γ + H ≤ 2*K := by
    have hh : H/(2-2^γ) ≤ K := le_add_of_nonneg_left (by positivity)
    have ht := (div_le_iff₀ hs').mp hh
    linarith
  have large (z : E) (hz : 1 ≤ ‖z‖) : |u (x+z)-u x| ≤ K*‖z‖^γ := by
    apply (abs_sub _ _).trans
    apply (add_le_add (hu _) (hu _)).trans
    apply le_trans _ (le_mul_of_one_le_right hk (Real.one_le_rpow hz hg.le))
    unfold K
    rw [← two_mul]
    exact le_add_of_nonneg_right (by positivity)
  have go (n : ℕ) (z : E) (hz : 1 ≤ (2:ℝ)^n*‖z‖) :
      |u (x+z)-u x| ≤ K * ‖z‖^γ := by
    induction n generalizing z with
    | zero => exact large z (by simpa using hz)
    | succ n ih =>
      by_cases hl : 1 ≤ ‖z‖
      · exact large z hl
      have hp : 0 < ‖z‖ := by
        apply lt_of_le_of_ne (norm_nonneg _)
        intro he
        norm_num [← he] at hz
      have h2 : ‖z+z‖ = 2*‖z‖ := by
        rw [← two_smul ℝ z,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hd := ih (z+z) (by rw [h2,← mul_assoc,← pow_succ];exact hz)
      rw [h2,Real.mul_rpow (by norm_num) hp.le,← add_assoc] at hd
      have hq := hQ z hp (lt_of_not_ge hl)
      rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < ‖z‖^β),
        div_le_iff₀ (by positivity)] at hq
      rw [show H*‖z‖^α*‖z‖^β = H*‖z‖^γ by unfold γ; rw [Real.rpow_add hp]; ring] at hq
      have hk' := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ ‖z‖^γ)
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hd).1,(abs_le.mp hq).2],
        by linarith [(abs_le.mp hd).2,(abs_le.mp hq).1]⟩
  by_cases he : h = 0
  · simp [he,Real.zero_rpow (by linarith : β+α ≠ 0)]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/‖h‖) (by norm_num : (1:ℝ)<2)
  exact go n h ((div_lt_iff₀ (norm_pos_iff.mpr he)).mp hn).le

#print axioms differenceGain

end

variable [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- claim: F4-t14-3@1
/-- Theorem 14.3 via Lemma 14.1, p. 40. A signed integrable kernel
perturbation costs at most 4 κ times the global sup bound. This is a
bound on each absolutely converging linear operator. Passing to extrema
and applying Theorem 12.1 for viscosity solutions remain separate. -/
theorem perturbation (K₁ K₂ u : E → ℝ) (x : E) {B κ : ℝ}
    (hB : 0 ≤ B) (hu : ∀ y, |u y| ≤ B)
    (hκ : ∫ z, |K₂ z| ≤ κ) (hk : Integrable K₂)
    (hi : Integrable (fun z => delta u x z * K₁ z))
    (hi' : Integrable (fun z => delta u x z * K₂ z)) :
    |(∫ z, delta u x z * (K₁ z + K₂ z)) - ∫ z, delta u x z * K₁ z| ≤ 4*B*κ := by
  simp_rw [mul_add]
  rw [integral_add hi hi',add_sub_cancel_left,← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (hk.abs.const_mul (4*B)) _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hb (a b : E) : |u a - u b| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hu a) (hu b)).trans_eq (by ring))
  rw [delta,abs_neg,Increment.second,Increment.diff]
  exact (abs_sub _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by ring))

#print axioms perturbation

-- claim: F4-t14-4@1
/-- Theorem 14.4, (14.2), pp. 39-41. For one tail of a cutoff
difference quotient, move the shift from the translated data to the full
kernel by a change of variables. Its integral translation hypothesis
bounds this contribution uniformly for β ≤ 1. The reflected tail follows
with the opposite shift. Interior localization, iteration and viscosity
regularity are separate. -/
theorem tailDifference (K w : E → ℝ) (x h : E) (S : Set E) {B C β : ℝ}
    (hh : 0 < ‖h‖) (hh' : ‖h‖ ≤ 1) (hβ : β ≤ 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hw : ∀ y, |w y| ≤ B)
    (hs : ∀ z ∉ S, w (x+z) = 0)
    (hi : Integrable (fun z => K z * w (x+z)))
    (hi' : Integrable (fun z => K (z-h) * w (x+z)))
    (hk : IntegrableOn (fun z => |K (z-h) - K z|) S)
    (ht : ∫ z in S, |K (z-h) - K z| ≤ C*‖h‖) :
    |((∫ z, K z * w (x+z+h)) - ∫ z, K z * w (x+z)) / ‖h‖^β| ≤ C*B := by
  have he : (∫ z, K z * w (x+z+h)) = ∫ z, K (z-h) * w (x+z) := by
    rw [← integral_add_right_eq_self (fun z => K (z-h) * w (x+z)) h]
    simp only [add_sub_cancel_right,add_assoc]
  have hz : ∀ z ∉ S, K (z-h) * w (x+z) - K z * w (x+z) = 0 := by
    intro z hn
    simp [hs z hn]
  rw [he,← integral_sub hi' hi,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    abs_div,abs_of_pos (by positivity : 0 < ‖h‖^β),div_le_iff₀ (by positivity),← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (hk.mul_const B) _)
  · rw [integral_mul_const]
    have hpow : ‖h‖ ≤ ‖h‖^β :=
      (Real.rpow_one ‖h‖).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hh hh' hβ)
    exact (mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_left hpow hC)) hB).trans_eq
      (by ring)
  filter_upwards with z
  rw [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hw _) (abs_nonneg _)

#print axioms tailDifference

end NonLocalLib.Application.F4
