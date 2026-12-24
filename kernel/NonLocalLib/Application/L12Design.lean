module

public import NonLocalLib.Application.L12Rate
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.L12.Sampling

/-!
# L12 · Learning a law with control of empirical conditioning

The coercivity in (6) is a population condition. It does not by itself
keep the least-squares design away from singularity on a rare sample.
We impose an integrable inverse lower singular value on trial-space
differences. No boundedness of the returned estimator is assumed.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M L N : ℕ} [NeZero M] [NeZero L] [NeZero N]
    {R B s : ℝ} {φ q w : ℝ → ℝ}

abbrev Sample (E : Type*) (M L N : ℕ) := Fin M → Fin L → Fin N → E

def field (φ : ℝ → ℝ) (x : Fin N → E) (i : Fin N) :=
  (N:ℝ)⁻¹ • ∑ j, force φ (x j - x i)

def loss (X : Sample E M L N) (q φ : ℝ → ℝ) :=
  ((M:ℝ) * L * N)⁻¹ *
    ∑ m, ∑ l, ∑ i, ‖field q (X m l) i - field φ (X m l) i‖^2

def weighted (ρ : Measure ℝ) (q φ : ℝ → ℝ) :=
  √(∫ r, (r*(q r - φ r))^2 ∂ρ)

omit [NeZero M] [NeZero L] in
private theorem field_bound (hb : ∀ r, 0 ≤ r → |r*(q r - φ r)| ≤ B)
    (x : Fin N → E) (i : Fin N) :
    ‖field q x i - field φ x i‖ ≤ B := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  simp only [field,← smul_sub,← Finset.sum_sub_distrib,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN)]
  have bound (j : Fin N) : ‖force q (x j - x i) - force φ (x j - x i)‖ ≤ B := by
    rw [force,force,← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
    simpa only [abs_mul,abs_of_nonneg (norm_nonneg _)] using hb ‖x j - x i‖ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => bound j)) (inv_pos.mpr hN).le).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hN.ne' _

private theorem trial (X : Sample E M L N) (hb : ∀ r, 0 ≤ r → |r*(q r - φ r)| ≤ B) :
    loss X q φ ≤ B^2 := by
  unfold loss
  have h := field_bound (E := E) (N := N) hb
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h (X m l) i) 2) (by positivity)) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp
  exact le_rfl

private theorem design (X : Sample E M L N) (fit : loss X w φ ≤ loss X q φ)
    (hb : ∀ r, 0 ≤ r → |r*(q r - φ r)| ≤ B) :
    loss X w q ≤ 4 * B^2 := by
  have h (x y z : E) : ‖x-y‖^2 ≤ 2*‖x-z‖^2 + 2*‖y-z‖^2 := by
    have t := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev z y] at t
    exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
      (by linarith only [sq_nonneg (‖x-z‖-‖y-z‖)])
  have e : loss X w q ≤ 2*loss X w φ + 2*loss X q φ := by
    unfold loss
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ =>
        h (field w (X m l) i) (field q (X m l) i) (field φ (X m l) i))
      (by positivity)).trans_eq ?_
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  linarith only [fit,trial X hb,e]

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

private theorem prediction {H : Set (ℝ → ℝ)} (X : Sample E M L N)
    (prob : ∀ᵐ r ∂ρ, 0 ≤ r)
    (chosen : w ∈ H) (fit : loss X w φ ≤ loss X q φ)
    (finite : ∀ p ∈ H, Integrable (fun r => (r*(p r - φ r))^2) ρ)
    (moment : Integrable (fun r => (r*(w r - q r))^2) ρ)
    (hb : ∀ r, 0 ≤ r → |r*(q r - φ r)| ≤ B)
    {C : ℝ} (hc : 0 ≤ C)
    (coercive : weighted ρ w q ≤ C * √(loss X w q)) :
    weighted ρ w φ ≤ (3*C + 2) * B := by
  have b : 0 ≤ B := (abs_nonneg _).trans (hb 0 le_rfl)
  have h : √(loss X w q) ≤ 2*B := by
    refine Real.sqrt_le_iff.mpr ⟨?_,?_⟩
    · positivity
    exact (design X fit hb).trans_eq (by ring)
  have s := coercive.trans (mul_le_mul_of_nonneg_left h hc)
  have j : (∫ r, (r*(w r - φ r))^2 ∂ρ) ≤
      2 * weighted ρ w q ^ 2 + 2 * B^2 := by
    unfold weighted
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    refine le_trans (integral_mono_ae (finite w chosen)
      ((moment.const_mul 2).add (integrable_const (2*B^2))) ?_) ?_
    · filter_upwards [prob] with r hr
      have p := pow_le_pow_left₀ (abs_nonneg _) (hb r hr) 2
      rw [sq_abs] at p
      change _ ≤ 2*(r*(w r-q r))^2 + 2*B^2
      linarith only [p,sq_nonneg (r*(w r-q r) - r*(q r-φ r))]
    simp only [Pi.add_apply]
    rw [integral_add (moment.const_mul 2) (integrable_const _),integral_const_mul,integral_const]
    simp
  refine Real.sqrt_le_iff.mpr ⟨?_,?_⟩
  · positivity
  have a := pow_le_pow_left₀ (show 0 ≤ weighted ρ w q from Real.sqrt_nonneg _) s 2
  nlinarith only [a,j,sq_nonneg B,sq_nonneg (C*B),mul_nonneg hc (sq_nonneg B)]

-- claim: L12-t3-3@2
/-- Theorem 3.3 under a moment condition on the empirical design.
The observations are exact particle velocities (1). The weighted law
error uses the fixed pair-distance distribution of (5). Trial functions
have fixed realizations on [0,R] and vanish for larger radii. -/
theorem expected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → Sample E M L N) {H : Set (ℝ → ℝ)} {w : Ω → ℝ → ℝ}
    {C : Ω → ℝ} {c n A : ℝ}
    (nM : 1 < (M:ℝ)) (hs : 0 < s) (hc : 0 < c) (ha : 0 ≤ A)
    (nstar : ((M:ℝ)/log M)^(1/(2*s+1)) ≤ n)
    (prob : ∀ᵐ r ∂ρ, 0 ≤ r) (candidate : q ∈ H)
    (finite : ∀ p ∈ H, Integrable (fun r => (r*(p r - φ r))^2) ρ)
    (diff : ∀ u ∈ H, ∀ v ∈ H, Integrable (fun r => (r*(u r - v r))^2) ρ)
    (bias : ∀ r, 0 ≤ r → |r*(q r - φ r)| ≤ A*n^(-s))
    (condition : ∀ᵐ o ∂μ, 0 ≤ C o ∧ ∀ u ∈ H, ∀ v ∈ H,
      weighted ρ u v ≤ C o * √(loss (X o) u v))
    (moment : Integrable C μ) (bound : (∫ o, C o ∂μ) ≤ 1/c)
    (fit : ∀ᵐ o ∂μ, w o ∈ H ∧ IsMinOn (fun r => loss (X o) r φ) H (w o))
    (meas : AEStronglyMeasurable (fun o => weighted ρ (w o) φ) μ) :
    Integrable (fun o => weighted ρ (w o) φ) μ ∧
    (∫ o, weighted ρ (w o) φ ∂μ) ≤
      (3/c+2)*A * (log M / (M:ℝ))^(s/(2*s+1)) := by
  have m : 0 < (M:ℝ) := zero_lt_one.trans nM
  have logm := Real.log_pos nM
  have hn : 0 < n := lt_of_lt_of_le (by positivity) nstar
  have power : n^(-s) ≤ (log M / (M:ℝ))^(s/(2*s+1)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) nstar (by linarith : -s ≤ 0)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity),show 1 / (2*s+1) * -s = -(s/(2*s+1)) by ring,
      Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]
  let D := fun o => (3*C o+2)*(A*n^(-s))
  have hi : Integrable D μ := ((moment.const_mul 3).add (integrable_const 2)).mul_const _
  have h : ∀ᵐ o ∂μ, weighted ρ (w o) φ ≤ D o := by
    filter_upwards [condition,fit] with o h₁ h₂
    exact prediction (X o) prob h₂.1 (h₂.2 candidate) finite
      (diff _ h₂.1 _ candidate) bias h₁.1 (h₁.2 _ h₂.1 _ candidate)
  have i : Integrable (fun o => weighted ρ (w o) φ) μ := by
    apply hi.mono' meas
    filter_upwards [h] with o ho
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ weighted ρ (w o) φ from Real.sqrt_nonneg _)]
    exact ho
  refine ⟨i,(integral_mono_ae i hi h).trans ?_⟩
  unfold D
  rw [integral_mul_const,integral_add (moment.const_mul 3) (integrable_const 2),
    integral_const_mul,integral_const,probReal_univ,one_smul,mul_assoc]
  exact mul_le_mul (by simp only [div_eq_mul_inv] at bound ⊢; linarith only [bound]) (mul_le_mul_of_nonneg_left power ha) (by positivity)
    (by positivity)

#print axioms expected

end NonLocalLib.Application.L12.Sampling
end
