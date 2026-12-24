module

public import NonLocalLib.Kernel.Flow
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Du, Ju and Lu (2019), Proposition 4.1, pp. 129–130. -/

public section
namespace NonLocalLib.Application.S14
open Set MeasureTheory NonLocalLib.Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- claim: S14-result-1@1
/-- Test the semidiscrete equations by the state and auxiliary flux,
use the negative adjoint identity, and obtain both the exact dissipation
identity and the L² bound. The periodic DG adjoint relation (Lemma 4.1),
existence of this trajectory and integrability are inputs. -/
theorem fluxStability {δ T : ℝ} (hT : 0 ≤ T) (γ : ℝ → ℝ)
    (hγ : ∀ s ∈ Ioc 0 δ, 0 ≤ γ s) (H K : ℝ → E → E → ℝ)
    (adj : ∀ s ∈ Ioc 0 δ, ∀ v w, K s w v = -H s v w)
    (u u' : ℝ → E) (q : ℝ → ℝ → E)
    (hc : ContinuousOn u (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t)
    (eq : ∀ t ∈ Ioo 0 T, ∀ v, inner ℝ v (u' t) =
      2 * ∫ s in Ioc 0 δ, s ^ 2 * γ s * K s (q t s) v)
    (aux : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioc 0 δ, ∀ w, H s (u t) w = inner ℝ (q t s) w)
    (finite : ∀ t ∈ Ioo 0 T, IntegrableOn (fun s => s ^ 2 * γ s * ‖q t s‖ ^ 2) (Ioc 0 δ)) :
    (∀ t ∈ Ioo 0 T, HasDerivAt (fun s => ‖u s‖ ^ 2 / 2)
      (-2 * ∫ s in Ioc 0 δ, s ^ 2 * γ s * ‖q t s‖ ^ 2) t) ∧
      ‖u T‖ ≤ ‖u 0‖ := by
  have work (t : ℝ) (ht : t ∈ Ioo 0 T) :
      inner ℝ (u t) (u' t) = -2 * ∫ s in Ioc 0 δ, s ^ 2 * γ s * ‖q t s‖ ^ 2 := by
    rw [eq t ht, neg_mul, ← mul_neg, ← integral_neg]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [adj s hs, aux t ht s hs, real_inner_self_eq_norm_sq, mul_neg]
  constructor
  · intro t ht
    have hh := (hd t ht).norm_sq.div_const (2 : ℝ)
    rw [work t ht, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
    exact hh
  · have diss (t : ℝ) (ht : t ∈ Ioo 0 T) :
        inner ℝ (u t) (u' t) ≤ -(0 : ℝ) * ‖u t‖ ^ 2 := by
      rw [work t ht, neg_zero, zero_mul]
      have hp : 0 ≤ ∫ s in Ioc 0 δ, s ^ 2 * γ s * ‖q t s‖ ^ 2 := by
        have hi := finite t ht
        have hz : IntegrableOn (fun _ => (0 : ℝ)) (Ioc 0 δ) := integrable_zero _ _ _
        have hm := setIntegral_mono_on hz hi measurableSet_Ioc (fun s hs =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (hγ s hs)) (sq_nonneg _))
        simpa only [integral_zero] using hm
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp
    simpa using Flow.decay (β := 0) hT u hc (fun t ht => ⟨_, hd t ht, diss t ht⟩)
#print axioms fluxStability

end NonLocalLib.Application.S14
