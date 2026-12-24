module

public import NonLocalLib.Application.S15JumpEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · Identifying the spectral projections

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

The odd trigonometric polynomials are the Fourier projections onto
the chosen N positive odd sine frequencies. The proof also detects
the vanishing coefficients at the other sine frequencies. The
averaged right-hand side uses the same projection.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

def sineCoefficient (u : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ t in Icc (-π) π, u t * sin (n*t)) / π

def cosineCoefficient (u : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ t in Icc (-π) π, u t * cos (n*t)) / π

def polynomial (b : ℕ → ℝ) (N : ℕ) (t : ℝ) := ∑ j ∈ Finset.range N, b j * wave j t

def oddProjection (N : ℕ) (u : ℝ → ℝ) : ℝ → ℝ :=
  polynomial (fun j => sineCoefficient u (2*j+1)) N

lemma cosine_integral (n : ℤ) :
    (∫ t in Icc (-π) π, cos (n*t)) = if n = 0 then 2*π else 0 := by
  by_cases hn : n = 0
  · simp [hn,Real.volume_real_Icc]
    rw [max_eq_left (by positivity)]
    ring
  rw [ite_eq_right hn]
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => sin (n*t) / n) (cos (n*x)) x := by
    convert (((hasDerivAt_id' x).const_mul (n:ℝ)).sin.div_const (n:ℝ)) using 1
    field_simp
  have hc : Continuous (fun t : ℝ => cos (n*t)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (neg_le_self pi_pos.le), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _)]
  simp [mul_neg,sin_int_mul_pi]

lemma sine_product (m n : ℕ) (hm : 0 < m) :
    (∫ t in Icc (-π) π, sin (m*t) * sin (n*t)) = if m = n then π else 0 := by
  let F (i : ℤ) := fun t : ℝ => cos (i*t)
  have hi (i : ℤ) : IntegrableOn (F i) (Icc (-π) π) volume :=
    (show Continuous (F i) by unfold F; fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have he (t : ℝ) : sin (m*t) * sin (n*t) = (F (m-n) t - F (m+n) t) / 2 := by
    unfold F
    push_cast
    rw [sub_mul,add_mul,← two_mul_sin_mul_sin]
    ring
  simp only [he]
  rw [integral_div,integral_sub (hi _) (hi _)]
  unfold F
  rw [cosine_integral,cosine_integral,ite_eq_right (show (m:ℤ)+n ≠ 0 by omega)]
  by_cases hx : m = n
  · rw [ite_eq_left (show (m:ℤ)-n = 0 by omega),ite_eq_left hx]
    ring
  · rw [ite_eq_right (show (m:ℤ)-n ≠ 0 by omega),ite_eq_right hx]
    ring

lemma polynomial_continuous (b : ℕ → ℝ) (N : ℕ) : Continuous (polynomial b N) :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (wave_continuous j))

lemma polynomial_sine (b : ℕ → ℝ) (N n : ℕ) :
    sineCoefficient (polynomial b N) n =
      ∑ j ∈ Finset.range N, if 2*j+1 = n then b j else 0 := by
  simp only [sineCoefficient,polynomial,Finset.sum_mul]
  rw [integral_finsetSum,Finset.sum_div]
  · refine Finset.sum_congr rfl ?_
    intro j _
    simp only [mul_assoc,integral_const_mul,wave,freq_cast]
    rw [sine_product (2*j+1) n (by omega)]
    split
    · field_simp
    · ring
  · intro j _
    exact (show Continuous (fun t : ℝ => b j * wave j t * sin (n*t)) by
      unfold wave; fun_prop).continuousOn.integrableOn_compact isCompact_Icc

lemma polynomial_odd (b : ℕ → ℝ) (N t) : polynomial b N (-t) = -polynomial b N t := by
  simp only [polynomial,wave,mul_neg,sin_neg,Finset.sum_neg_distrib]

lemma cosine_of_odd {u : ℝ → ℝ} (ho : ∀ t, u (-t) = -u t) (n : ℕ) :
    cosineCoefficient u n = 0 := by
  rw [cosineCoefficient,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (neg_le_self pi_pos.le)]
  have hs := intervalIntegral.integral_comp_neg (a := -π) (b := π)
    (fun t : ℝ => u t * cos (n*t))
  simp only [ho,intervalIntegral.integral_neg,neg_neg,mul_neg,cos_neg,neg_mul] at hs
  rw [div_eq_zero_iff]
  left
  linarith

#print axioms sine_product
#print axioms polynomial_sine

structure Expansion (u : ℝ → ℝ) (b : ℕ → ℝ) : Prop where
  odd : ∀ j, sineCoefficient u (2*j+1) = b j
  even : ∀ j, sineCoefficient u (2*j) = 0
  cosine : ∀ j, cosineCoefficient u j = 0

lemma Expansion.projection {u : ℝ → ℝ} {b : ℕ → ℝ} (h : Expansion u b) (N : ℕ) :
    oddProjection N u = polynomial b N := by
  simp only [oddProjection,h.odd]

lemma identify {b : ℕ → ℝ} {B : ℝ} {u : ℝ → ℝ}
    (hb : ∀ N t, |polynomial b N t| ≤ B)
    (hl : ∀ t, Tendsto (fun N => polynomial b N t) atTop (𝓝 (u t))) :
    Expansion u b := by
  have he (n : ℕ) : Tendsto (fun N => sineCoefficient (polynomial b N) n) atTop
      (𝓝 (sineCoefficient u n)) := by
    unfold sineCoefficient
    apply Tendsto.div_const
    refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_
      (integrableOn_const) ?_ ?_
    · exact fun N => ((polynomial_continuous b N).mul (continuous_sin.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact fun N => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hb N t)
    · exact Eventually.of_forall fun t => (hl t).mul_const _
  constructor
  · intro j
    refine tendsto_nhds_unique (he _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop j] with N hj
    rw [polynomial_sine]
    have hh (i : ℕ) : 2*i+1 = 2*j+1 ↔ i = j := by omega
    simp only [hh, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left hj]
  · intro j
    refine tendsto_nhds_unique (he _) (tendsto_const_nhds.congr' ?_)
    refine Eventually.of_forall fun N => ?_
    dsimp only
    rw [polynomial_sine]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)).symm
  · intro j
    apply cosine_of_odd
    intro t
    have h := hl (-t)
    simp only [polynomial_odd] at h
    exact tendsto_nhds_unique h (hl t).neg

#print axioms identify

end NonLocalLib.Application.S15.FourierJump
