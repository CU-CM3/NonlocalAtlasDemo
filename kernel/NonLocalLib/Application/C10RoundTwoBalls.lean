module

public import NonLocalLib.Application.C10
public import NonLocalLib.Kernel.CFBallCut
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Translation
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

variable {n : ℕ} {s : ℝ}

def correction (s : ℝ) (w : Space n → ℝ) (φ : Space n → Space n) (x : Space n) :=
  ∫ z, (w (x+z) - w x) * trace (kernel (normalization n s) s) φ x z

theorem productAt (s : ℝ) (w : Space n → ℝ) (φ : Space n → Space n) (x : Space n)
    (h₁ : Integrable (trace (kernel (normalization n s) s) φ x))
    (h₂ : Integrable (slope (kernel (normalization n s) s) w x))
    (h₃ : Integrable (fun z => (w (x+z) - w x) * trace (kernel (normalization n s) s) φ x z)) :
    div s (fun y => w y • φ y) x =
      w x * div s φ x + ⟪φ x,grad s w x⟫ + correction s w φ x := by
  let K := kernel (normalization n s) s (E:=Space n)
  have hi : Integrable (fun z => ⟪φ x,slope K w x z⟫) :=
    h₂.const_inner (φ x)
  rw [div,div,divergence,divergence,grad,gradient,correction,
    ← integral_const_mul,← integral_inner h₂,← integral_add (h₁.const_mul _) hi,
    ← integral_add (f:=fun z => w x * trace K φ x z + ⟪φ x,slope K w x z⟫)
      ((h₁.const_mul (w x)).add hi) h₃]
  apply integral_congr_ae
  filter_upwards with z
  unfold K
  simp only [trace,Translation.slope,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
  ring

-- claim: C10-t5-2@1
/-- Theorem 5.2, (5.2), p. 39. At a radius with the integration-by-parts
identity for the localized field, expand its fractional divergence and
integrate the actual three terms over E. The extension of the test
formula to the discontinuous ball cutoff at almost every radius and
the integrability hypotheses require the cutoff limit argument. -/
theorem ballParts {E B : Set (Space n)} (hB : MeasurableSet B)
    (s : ℝ) (φ : Space n → Space n) (μ : Measure (Space n)) (θ : Space n → Space n)
    (h : let w := B.indicator (fun _ => (1:ℝ))
         let K := kernel (normalization n s) s (E:=Space n)
         (∀ᵐ x ∂volume.restrict E, Integrable (trace K φ x) ∧
           Integrable (slope K w x) ∧
           Integrable (fun z => (w (x+z) - w x) * trace K φ x z)) ∧
         IntegrableOn (fun x => w x * div s φ x) E ∧
         IntegrableOn (fun x => ⟪φ x,grad s w x⟫) E ∧
         IntegrableOn (correction s w φ) E ∧
         (∫ x in E, div s (fun y => w y • φ y) x) = -(∫ x in B, ⟪φ x,θ x⟫ ∂μ)) :
    let w := B.indicator (fun _ => (1:ℝ))
    (∫ x in E ∩ B, div s φ x) + (∫ x in E, ⟪φ x,grad s w x⟫) +
      (∫ x in E, correction s w φ x) = -(∫ x in B, ⟪φ x,θ x⟫ ∂μ) := by
  let w := B.indicator (fun _ => (1:ℝ))
  obtain ⟨hi,h₁,h₂,h₃,hb⟩ := h
  have he : (∫ x in E ∩ B, div s φ x) = ∫ x in E, w x * div s φ x := by
    rw [← setIntegral_indicator hB]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ B <;> simp [w,hx]
  dsimp only
  rw [he,← integral_add h₁ h₂,← integral_add
    (f:=fun x => w x * div s φ x + ⟪φ x,grad s w x⟫) (h₁.add h₂) h₃,← hb]
  apply integral_congr_ae
  filter_upwards [hi] with x hx
  exact (productAt s w φ x hx.1 hx.2.1 hx.2.2).symm

#print axioms ballParts

def sphereCost (s : ℝ) (a : Space n) (r : ℝ) :=
  (∫⁻ x in ball a r, ∫⁻ y in (ball a r)ᶜ, ENNReal.ofReal (weight s (y-x))).toReal

-- claim: C10-t5-3@1
/-- Theorem 5.3, pp. 41-42. At any good radius, derive both variation
estimates with the correct exponent n-s. The sphere interaction bound
comes from integrating the boundary shell. Assume the localized identity
(5.2), its remainder bound, a test witnessing (5.10) and its interior
term estimate. Existence of these data and passage from almost every
radius to every sufficiently small radius are not included. -/
theorem perimeterDecay [NeZero n] (hs : 0 < s) (hs' : s < 1) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Space n, ∀ r : ℝ, 0 < r →
      ∀ E : Set (Space n), MeasurableSet E →
      ∀ μ : Measure (Space n), ∀ θ : Space n → Space n,
      ∀ J : (Space n → Space n) → ℝ,
      let B := ball a r
      μ B < ⊤ → (∀ᵐ x ∂μ.restrict B, ‖θ x‖ ≤ 1) →
      (∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ x, ‖φ x‖ ≤ 1) →
        (∫ x in E ∩ B, div s φ x) + J φ = -(∫ x in B, ⟪φ x,θ x⟫ ∂μ) ∧
        |J φ| ≤ D*sphereCost s a r) →
      (∃ φ : Space n → Space n, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        (∀ x, ‖φ x‖ ≤ 1) ∧ μ.real B / 2 ≤ ∫ x in B, ⟪φ x,θ x⟫ ∂μ ∧
        |∫ x in E ∩ B, div s φ x| ≤ D*sphereCost s a r) →
      μ.real B ≤ C*r^((n:ℝ)-s) ∧
        BddAbove (tests s ((E ∩ B).indicator (fun _ => (1:ℝ)))) ∧
        sSup (tests s ((E ∩ B).indicator (fun _ => (1:ℝ)))) ≤ C*r^((n:ℝ)-s) := by
  obtain ⟨A,hA,h⟩ := BallCut.ballInteraction (E:=Space n) hs hs'
  refine ⟨5*D*A+1,by positivity,?_⟩
  intro a r hr E hE μ θ J B hμ hn hparts htest
  have hcost : sphereCost s a r ≤ A*r^((n:ℝ)-s) := by
    simpa [Space,sphereCost] using ENNReal.toReal_le_of_le_ofReal
      (by positivity) (h a r hr)
  have hD' := mul_le_mul_of_nonneg_left hcost hD
  have hpos : 0 < r^((n:ℝ)-s) := by positivity
  have hd : 0 ≤ D * (A*r^((n:ℝ)-s)) := by positivity
  obtain ⟨φ,hφ,hc,hb,hlarge,hsmall⟩ := htest
  obtain ⟨hid,hrem⟩ := hparts φ hφ hc hb
  have hm : μ.real B ≤ 4*D*A*r^((n:ℝ)-s) := by
    linarith [(abs_le.mp hrem).1,(abs_le.mp hsmall).1]
  have hf : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ];exact hμ⟩
  have bound : ∀ z ∈ tests s ((E ∩ B).indicator (fun _ => (1:ℝ))),
      z ≤ (5*D*A+1)*r^((n:ℝ)-s) := by
    rintro _ ⟨ψ,hψ,hcs,hb',rfl⟩
    have he : (∫ x, (E ∩ B).indicator (fun _ => (1:ℝ)) x * div s ψ x) =
        ∫ x in E ∩ B, div s ψ x := by
      rw [← integral_indicator (hE.inter measurableSet_ball)]
      apply integral_congr_ae
      filter_upwards with x
      unfold B
      by_cases hx : x ∈ E ∩ ball a r <;> simp [hx]
    rw [he]
    obtain ⟨hi,hj⟩ := hparts ψ hψ hcs hb'
    have hp : |∫ x in B, ⟪ψ x,θ x⟫ ∂μ| ≤ μ.real B := by
      rw [← Real.norm_eq_abs]
      apply le_trans (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) _)
      · simp [measureReal_def]
      filter_upwards [hn] with x hx
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul (hb' x) hx (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    linarith [(abs_le.mp hp).1,(abs_le.mp hj).1]
  exact ⟨by linarith,⟨_,bound⟩,csSup_le (tests_nonempty _ _) bound⟩

#print axioms perimeterDecay

end NonLocalLib.Application.C10
