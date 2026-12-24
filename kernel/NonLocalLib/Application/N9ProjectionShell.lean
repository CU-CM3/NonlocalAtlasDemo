module

public import NonLocalLib.Application.N9ProjectionRates
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Coercivity for singular radial diffusion

Du and Tian, arXiv:1805.08261v2 (2019), Proposition 11 on pp. 12–13.
https://arxiv.org/pdf/1805.08261v2

At high frequencies we retain a thin radial shell where the oscillatory
integrand has a fixed positive average. Its length cancels the extra
factor of the frequency in the radial density.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.N9.FixedHorizon

variable {d : ℕ} {δ β ν η t a b : ℝ} {q g ω w : ℝ → ℝ}

variable {α m r : ℝ}

/-- Assumption (3.23) on the unscaled radial profile. -/
def Singular (d : ℕ) (ω : ℝ → ℝ) (α m : ℝ) : Prop :=
  ∀ r ∈ Ioo (0 : ℝ) 1, m / r ^ ((d : ℝ) + 2 * α) ≤ ω r

def shell (t : ℝ) := Icc ((1/2) / t) ((3/4) / t)

lemma shell_bounds (ht : 1 ≤ t) (hr : r ∈ shell t) :
    r ∈ Ioo (0 : ℝ) 1 ∧ 1/2 ≤ t*r ∧ t*r ≤ 3/4 := by
  have ht' := zero_lt_one.trans_le ht
  have h1 := (div_le_iff₀ ht').mp hr.1
  have h2 := (le_div_iff₀ ht').mp hr.2
  have hr' : 0 < r := lt_of_lt_of_le (by positivity : 0 < 1/2/t) hr.1
  have hr1 := le_mul_of_one_le_right hr'.le ht
  exact ⟨⟨hr',by linarith⟩,by linarith,by linarith⟩

lemma shell_radial (hd : d = 2 ∨ d = 3) (h : Singular d ω α m)
    (hm : 0 < m) (ha : 0 ≤ α) (ht : 1 ≤ t) (hr : r ∈ shell t) :
    m * t ^ (1 + 2*α) ≤ radial d ω r := by
  obtain ⟨h₀,_,h₁⟩ := shell_bounds ht hr
  have ht' := zero_lt_one.trans_le ht
  have hp := h₀.1
  have he : 1 ≤ d := by rcases hd with rfl | rfl <;> decide
  have hi : t ≤ r⁻¹ := by rw [← one_div, le_div_iff₀ hp]; linarith
  rw [radial,ite_eq_left h₀]
  calc
    _ ≤ m * (r⁻¹) ^ (1 + 2*α) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht'.le hi (by positivity)) hm.le
    _ = r ^ (d - 1) * (m / r ^ ((d : ℝ) + 2*α)) := by
      have hu : (r⁻¹) ^ (1 + 2*α) = r ^ (d - 1) / r ^ ((d : ℝ) + 2*α) := by
        rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, ← Real.rpow_natCast,
          ← Real.rpow_sub hp, Nat.cast_sub he, Nat.cast_one]
        congr 1
        ring
      rw [hu]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _ h₀) (pow_nonneg hp.le _)

def shellConstant : ℝ := (π/6) * (1/2 * (2/π^2 * (1/2)^2)) * (1/2)^2

lemma shellConstant_pos : 0 < shellConstant := by unfold shellConstant; positivity

lemma shell_average (ht : 1 ≤ t) (hr : r ∈ shell t) : shellConstant ≤ average (t*r) := by
  obtain ⟨h₀,h₁,h₂⟩ := shell_bounds ht hr
  apply le_trans _ (average_small (by linarith : 0 ≤ t*r) (by linarith))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₁ 2) (by positivity)

lemma shell_integral {f : ℝ → ℝ} {b : ℝ} (ht : 1 ≤ t)
    (hf : Integrable f) (hn : ∀ r, 0 ≤ f r) (hb : ∀ r ∈ shell t, b ≤ f r) :
    (1/4/t) * b ≤ ∫ r, f r := by
  have hpos := zero_lt_one.trans_le ht
  have hlen : (3/4/t) - (1/2/t) = 1/4/t := by ring
  calc
    _ = ∫ _r in shell t, b := by
      rw [setIntegral_const, smul_eq_mul, shell, volume_real_Icc, hlen, max_eq_left (by positivity)]
    _ ≤ ∫ r in shell t, f r := setIntegral_mono_on
      (integrableOn_const (show volume (shell t) ≠ ⊤ by unfold shell; finiteness))
      hf.integrableOn measurableSet_Icc hb
    _ ≤ _ := setIntegral_le_integral hf (Filter.Eventually.of_forall hn)

lemma Data.shell_lower (H : Data d ω w β) (h : Singular d ω α m)
    (hm : 0 < m) (ha : 0 ≤ α) (ht : 1 ≤ t) :
    (angular d * m * shellConstant / 4) * t ^ (2 * α) ≤
      unitDiff d (radial d ω) t := by
  let q := radial d ω
  have hq : Diffusion q 1 := H.diffusion
  have hi : Integrable (fun r => q r * average (t*r)) := by
    simpa only [Function.uncurry, integrand, FixedHorizon.average, integral_const_mul] using
      (integrand_integrable hq t).integral_prod_right
  have hl := shell_integral ht hi
    (fun r => mul_nonneg (hq.nonnegative r) (average_nonneg _))
    (fun r hr => mul_le_mul (shell_radial H.dimension h hm ha ht hr)
      (shell_average ht hr) shellConstant_pos.le (hq.nonnegative r))
  apply le_trans _ (unitDiff_compare hq d t)
  rw [diffusion_swap hq, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (angular_pos d).le)
  have hp := zero_lt_one.trans_le ht
  rw [Real.rpow_add hp, Real.rpow_one]
  exact le_of_eq (by field_simp)

def Coercive (d : ℕ) (ω : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ δ r : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ r →
    r ^ (2*α) ≤ K * laplace d ω δ r

lemma Data.zeroth_order (H : Data d ω w β) : Coercive d ω 0 := by
  obtain ⟨K,hK,h⟩ := H.uniform
  have hp : 0 < K := by linarith
  refine ⟨K,hp,?_⟩
  intro δ r hδ hs hr
  rw [mul_zero, Real.rpow_zero]
  have hm := h δ r hδ hr
  rcases le_or_gt (δ*r) 1 with h1|h1
  · exact (one_le_pow₀ hr).trans (hm.low h1).1
  · apply (hm.high h1).1.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hp.le (pow_le_one₀ hδ.le hs)) hm.diffusion.le

/-- A horizon-uniform lower bound for the true diffusion multiplier. -/
theorem Data.singular_bound (H : Data d ω w β) (h : Singular d ω α m)
    (hm : 0 < m) (ha : α ∈ Ioo (0 : ℝ) 1) : Coercive d ω α := by
  let A := angular d * m * shellConstant / 4
  have hA : 0 < A :=
    div_pos (mul_pos (mul_pos (angular_pos d) hm) shellConstant_pos) (by norm_num)
  let K := max 2 A⁻¹
  have h2 : 2 ≤ K := le_max_left _ _
  have hk : A⁻¹ ≤ K := le_max_right _ _
  have hK : 0 < K := by linarith
  refine ⟨K,hK,?_⟩
  intro δ r hδ hs hr
  have hp := zero_lt_one.trans_le hr
  have he : 2*α ≤ 2 := by linarith [ha.2]
  rcases le_or_gt (δ*r) 1 with hlow|hhigh
  · have hx := Real.rpow_le_rpow_of_exponent_le hr he
    rw [Real.rpow_two] at hx
    exact hx.trans (H.low_bounds hδ hp h2 hlow).2.2.1
  · have ha' := H.shell_lower h hm ha.1.le hhigh.le
    have hsc : δ^2 ≤ δ^(2*α) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hs he
    have hl : A * r^(2*α) ≤ laplace d ω δ r := by
      rw [laplace, le_div_iff₀ (sq_pos_of_pos hδ)]
      apply le_trans _ ha'
      rw [Real.mul_rpow hδ.le hp.le]
      apply le_trans (mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ A * r^(2*α)))
      exact le_of_eq (by ring)
    have hka := (inv_le_iff_one_le_mul₀ hA).mp hk
    calc
      _ ≤ K * A * r^(2*α) := le_mul_of_one_le_left (by positivity) hka
      _ = K * (A * r^(2*α)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hK.le

#print axioms Data.shell_lower
#print axioms Data.zeroth_order
#print axioms Data.singular_bound

end NonLocalLib.Application.N9.LocalLimit
