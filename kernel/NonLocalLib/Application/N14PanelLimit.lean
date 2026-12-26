module

public import NonLocalLib.Application.N14PanelWeights
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · Paired tail mass in the fine-mesh limit

The two quadratic weights have different leading coefficients. Integrating
the odd basis before taking limits retains its negative part; the leading
coefficients of the two adjacent nodes sum to two for either rule.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open Real Set MeasureTheory Filter Topology

/-- Truncating the denominator outside the relevant range gives a globally
continuous integrand for the limit of the scaled weights. -/
def safe (p u : ℝ) := (1 / max (1/2 : ℝ) u)^p

theorem safe_cont (p : ℝ) : Continuous (safe p) := by
  have h (u : ℝ) : 0 < max (1/2 : ℝ) u := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  apply continuous_iff_continuousAt.mpr
  intro u
  unfold safe
  fun_prop (disch := first | (left; exact (one_div_pos.mpr (h _)).ne') | exact (h _).ne')

theorem pair_safe {n t : ℝ} (hn : 4 ≤ n) (ht : t ∈ Icc 0 2) (p : ℝ) :
    pair n p t = safe p (1 - n⁻¹*t) + safe p (1 + n⁻¹*t) := by
  have hn₀ : 0 < n := by linarith
  have hl : 0 ≤ n⁻¹*t := mul_nonneg (by positivity) ht.1
  have hu : n⁻¹*t ≤ 1/2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hn₀]
    linarith [ht.2]
  have e₁ : 1 - n⁻¹*t = (n-t)/n := by field_simp
  have e₂ : 1 + n⁻¹*t = (n+t)/n := by field_simp
  unfold pair safe
  rw [max_eq_right (by linarith : 1/2 ≤ 1-n⁻¹*t), max_eq_right (by linarith : 1/2 ≤ 1+n⁻¹*t),
    e₁, e₂, one_div, one_div, inv_div, inv_div]

theorem limit_integral (p : ℝ) {b : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 2)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun n : ℝ => ∫ t in (0:ℝ)..b, φ t * pair n p t)
      atTop (𝓝 ((∫ t in (0:ℝ)..b, φ t) * 2)) := by
  let g := fun r t : ℝ => φ t * (safe p (1 - r*t) + safe p (1 + r*t))
  have hg : Continuous (Function.uncurry g) := by
    change Continuous (fun x : ℝ × ℝ =>
      φ x.2 * (safe p (1 - x.1*x.2) + safe p (1 + x.1*x.2)))
    exact (hφ.comp continuous_snd).mul
      (((safe_cont p).comp (continuous_const.sub (continuous_fst.mul continuous_snd))).add
       ((safe_cont p).comp (continuous_const.add (continuous_fst.mul continuous_snd))))
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := g) (μ := volume) hg 0 b
  have l := (hc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have he : (∫ t in (0:ℝ)..b, g 0 t) = (∫ t in (0:ℝ)..b, φ t) * 2 := by
    rw [← intervalIntegral.integral_mul_const]
    congr 1
    ext t
    simp only [g, safe, zero_mul, sub_zero, add_zero, max_eq_right (show (1:ℝ)/2 ≤ 1 by norm_num),
      div_one, Real.one_rpow, one_add_one_eq_two]
  rw [← he]
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop (4:ℝ)] with n hn
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hb₀] at ht
  change g n⁻¹ t = φ t * pair n p t
  rw [pair_safe hn ⟨ht.1, ht.2.trans hb⟩]

def evenMass (q : Bool) : ℝ := if q then 4/3 else 1
def oddMass (q : Bool) : ℝ := if q then 2/3 else 1

theorem sum_mass (q : Bool) : evenMass q + oddMass q = 2 := by
  cases q <;> norm_num [oddMass, evenMass]

theorem even_limit (q : Bool) (p : ℝ) :
    Tendsto (fun n : ℝ => evenCoeff q n p) atTop (𝓝 (evenMass q)) := by
  have h := limit_integral p zero_le_one (by norm_num) (tent_cont q)
  rw [tent_mass] at h
  convert h using 2
  · rfl
  cases q <;> norm_num [evenMass]

theorem odd_limit (q : Bool) (p : ℝ) :
    Tendsto (fun n : ℝ => oddCoeff q n p) atTop (𝓝 (oddMass q)) := by
  cases q
  · exact even_limit false p
  · have h := limit_integral p (by norm_num) (le_refl 2) odd_cont
    rw [odd_int] at h
    convert h using 2
    · rfl
    norm_num [oddMass]

end NonLocalLib.Application.N14.Quadrature
