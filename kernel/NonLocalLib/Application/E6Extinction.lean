module

public import NonLocalLib.Kernel.Extinction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# De Pablo, Quirós, Rodríguez and Vázquez, Theorem 9.4, PDF p. 33

Use the displayed moment inequality after Proposition 8.3 and the Sobolev
estimate. The energy here is the integral of |u|^p. Keeping the integral
explicit avoids replacing that quantity by its p-th root during differentiation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6
open MeasureTheory NonLocalLib.Kernel.Extinction Set Real

variable {X : Type*} [MeasurableSpace X]

def moment (μ : Measure X) (u : ℝ → X → ℝ) (p t : ℝ) :=
  ∫ x, |u t x| ^ p ∂μ

/-- The critical integrability exponent closes the scalar differential
inequality without changing the underlying integral. -/
theorem exponent {N σ m : ℝ} (hσ : 0 < σ) (hN : σ < N)
    (hm : m < (N-σ)/N) :
    let p := (1-m)*N/σ
    1 < p ∧ (p+m-1)*N/(N-σ) = p := by
  have hN0 := hσ.trans hN
  have hp := sub_pos.mpr hN
  dsimp only
  constructor
  · rw [lt_div_iff₀ hσ]
    rw [lt_div_iff₀ hN0] at hm
    linarith
  · field_simp
    ring

-- archived version: E6-t9-4@2
/-- Derive finite extinction at every positive time above the explicit
threshold from the post-Sobolev moment inequality. Here N is the dimension
and p = (1−m) N/σ. Continuity, integrability and the derivative estimate for
the energy are hypotheses. The proof does not construct a weak solution
or justify testing it with a power. -/
theorem finiteExtinction (μ : Measure X) (u : ℝ → X → ℝ) (d : ℝ → ℝ)
    {N σ m C : ℝ} (hσ : 0 < σ) (hσN : σ < min 2 N)
    (hm : 0 < m ∧ m < (N-σ)/N) (hC : 0 < C) :
    let p := (1-m)*N/σ
    let q := (N-σ)/N
    (∀ t : ℝ, 0 ≤ t → Integrable (fun x => |u t x| ^ p) μ) →
    ContinuousOn (moment μ u p) (Ici 0) →
    (∀ t : ℝ, 0 < t → HasDerivAt (moment μ u p) (d t) t) →
    (∀ t : ℝ, 0 < t → d t + C * moment μ u ((p+m-1)*N/(N-σ)) t ^ q ≤ 0) →
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, u t =ᵐ[μ] 0 := by
  intro p q finite cont deriv inequality
  have hN := (lt_min_iff.mp hσN).2
  have hN0 := hσ.trans hN
  have hq : q < 1 := (div_lt_one hN0).mpr (sub_lt_self _ hσ)
  have hq' := sub_pos.mpr hq
  have hd := mul_pos hq' hC
  let J := moment μ u p
  have nonneg : ∀ r : ℝ, 0 ≤ J r := fun r =>
    integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _
  refine ⟨1 + J 0 ^ (1-q) / ((1-q)*C), ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (rpow_nonneg (nonneg 0) _) hd.le)
  intro t ht
  have ha := div_nonneg (rpow_nonneg (nonneg 0) (1-q)) hd.le
  have ht0 : 0 < t := by linarith
  apply zero_of_moment (finite t ht0.le)
  apply terminal (J := J) (d := d) ht0 hC hq
    (cont.mono fun _ h => h.1) (fun r _ => nonneg r) (fun r h => deriv r h.1)
  · intro r hr
    have h := inequality r hr.1
    rw [show (p+m-1)*N/(N-σ) = p from (exponent hσ hN hm.2).2] at h
    exact h
  · rw [mul_comm _ t, ← div_le_iff₀ hd]
    linarith
#print axioms finiteExtinction

end NonLocalLib.Application.E6
