module

public import NonLocalLib.Application.P6PowerBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P6 · The nonlocal Poincaré estimate for the energy completion

Du and Tian, arXiv:1710.05119v1 (2017), §5, Assumption 1,
Theorem 3 and equation (5.7), PDF pp. 10–11.
https://arxiv.org/pdf/1710.05119v1

The constant works simultaneously for all horizons in (0,D]. The
field and its gradient are L² limits of test pairs. We use the actual
period-one Haar measure and the two-sided Parseval identity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set NonLocalLib.Kernel.Periodic
open AddCircle (haarAddCircle)
open scoped Real
local instance period_coercivity_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {δ ε c α D : ℝ} {ρ : ℝ → ℝ}

lemma factor_neg (ρ : ℝ → ℝ) (δ : ℝ) (n : ℤ) :
    factor δ ρ (-n) = - factor δ ρ n := by
  simp only [factor,sineMoment,Int.cast_neg,mul_neg,neg_mul,Real.sin_neg,integral_neg]

lemma Singular.positive_bound (H : Singular ρ ε c α) (hd : 0 < δ) (hD : δ ≤ D)
    (n : ℤ) (hn : 0 < n) :
    2 * cutoff ε D * c ≤ factor δ (scaled ρ δ) n := by
  have hb := cutoff_pos H.radius (hd.trans_le hD)
  have he : cutoff ε D < ε :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self H.radius)
  have hb' : cutoff ε D < 1 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self one_pos)
  have hk : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  have hm := div_le_self hb.le hk
  have hz := div_pos hb (zero_lt_one.trans_le hk)
  have hr := (H.near hz le_rfl (hm.trans_lt he) (hm.trans hb'.le)).1
  exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * cutoff ε D)).trans
    (H.lower_mode hd hD n hn)

theorem Singular.absolute_bound (H : Singular ρ ε c α) (hd : 0 < δ) (hD : δ ≤ D)
    (n : ℤ) (hn : n ≠ 0) :
    2 * cutoff ε D * c ≤ |factor δ (scaled ρ δ) n| := by
  rcases lt_or_gt_of_ne hn with h | h
  · rw [← abs_neg,← factor_neg]
    exact (H.positive_bound hd hD _ (neg_pos.mpr h)).trans (le_abs_self _)
  · exact (H.positive_bound hd hD n h).trans (le_abs_self _)

lemma coefficient_norm (H : Profile ρ) (hd : 0 < δ) (n : ℤ)
    {p : Fields × Fields} (hp : p ∈ closure (testGraph δ ρ)) :
    ‖AddCircle.fourierCoeff (p.2 : Torus → ℂ) n‖ =
    |factor δ (scaled ρ δ) n| * ‖AddCircle.fourierCoeff (p.1 : Torus → ℂ) n‖ := by
  rw [closure_coefficient H hd n hp,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs]

lemma lower_energy (H : Singular ρ ε c α) (hd : 0 < δ) (hD : δ ≤ D)
    {p : Fields × Fields} (hp : p ∈ closure (testGraph δ ρ))
    (h0 : (∫ x, p.1 x ∂haarAddCircle) = 0) :
    (2 * cutoff ε D * c)^2 * (∫ x, ‖p.1 x‖ ^ 2 ∂haarAddCircle) ≤
      ∫ x, ‖p.2 x‖ ^ 2 ∂haarAddCircle := by
  apply hasSum_le _ ((AddCircle.hasSum_sq_fourierCoeff p.1).mul_left _)
    (AddCircle.hasSum_sq_fourierCoeff p.2)
  intro n
  by_cases hn : n = 0
  · subst n
    have hz : AddCircle.fourierCoeff (p.1 : Torus → ℂ) 0 = 0 := by
      simpa only [AddCircle.fourierCoeff,neg_zero,AddCircle.fourier_zero,one_smul] using h0
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sq_nonneg _
  · have hb := cutoff_pos H.radius (hd.trans_le hD)
    have hc := H.coefficient
    rw [coefficient_norm H.toProfile hd n hp,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (H.absolute_bound hd hD n hn) (norm_nonneg _)) 2

/-- Theorem 3. A single constant for every mean-zero field and every
positive horizon at most D. The statement permits arbitrary finite D. -/
theorem poincare (H : Singular ρ ε c α) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ > 0, δ ≤ D → ∀ p ∈ closure (testGraph δ ρ),
      (∫ x, p.1 x ∂haarAddCircle) = 0 →
      (∫ x, ‖p.1 x‖ ^ 2 ∂haarAddCircle) ≤ C * (∫ x, ‖p.2 x‖ ^ 2 ∂haarAddCircle) := by
  have hb := cutoff_pos H.radius hD
  have hc := H.coefficient
  have hh : 0 < (2 * cutoff ε D * c)^2 := by positivity
  exact ⟨_,inv_pos.mpr hh,fun _ hd hδ _ hp h0 =>
    (le_inv_mul_iff₀ hh).mpr (lower_energy H hd hδ hp h0)⟩

#print axioms Singular.absolute_bound
#print axioms poincare

end NonLocalLib.Application.P6.Scaling
