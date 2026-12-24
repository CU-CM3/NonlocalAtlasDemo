module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# E6 · Linear Dirichlet flow in spectral coordinates

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 p. 11.
-/

public section
namespace NonLocalLib.Application.E6Spectrum
open Real Set

theorem mode_unique {v : ℝ → ℝ} {a T : ℝ} (ht : 0 < T)
    (hc : ContinuousOn v (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt v (-a * v t) t) :
    v T = v 0 * exp (-a*T) := by
  let w := fun t : ℝ => v t * exp (a*t)
  have hw : ContinuousOn w (Icc 0 T) :=
    hc.mul (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hf : ∀ t ∈ Ioo 0 T, HasDerivAt w 0 t := by
    intro t ht'
    have h := (hd t ht').mul (((hasDerivAt_id' t).const_mul a).exp)
    convert h using 1
    ring
  obtain ⟨t, _, h⟩ := exists_hasDerivAt_eq_slope w (fun _ => 0) ht hw hf
  rw [sub_zero, eq_div_iff ht.ne', zero_mul, eq_comm, sub_eq_zero] at h
  simp only [w, mul_zero, exp_zero, mul_one] at h
  rw [neg_mul, exp_neg, ← div_eq_mul_inv]
  exact (eq_div_iff (exp_pos _).ne').mpr h

-- claim: E6-t4-1@1
/-- Linear specialization m = 1, in eigenfunction coordinates for
square-summable data. Construct and identify the unique evolution of
each mode, then prove summability of the fractional energy at positive
times without assuming finite initial energy. The equivalence to weak
solutions in space, the nonlinear cases and L¹ data remain separate. -/
theorem dirichlet_modes {σ : ℝ} {lam f : ℕ → ℝ} (hp : ∀ k, 0 < lam k)
    (hf : Summable fun k => (f k)^2) :
    let a := fun k => lam k ^ (σ/2)
    ∃ u : ℝ → ℕ → ℝ, (∀ k, u 0 k = f k) ∧
      (∀ t k, HasDerivAt (fun s => u s k) (-a k * u t k) t) ∧
      (∀ t > 0, Summable (fun k => a k * (u t k)^2)) ∧
      (∀ T > 0, ∀ v : ℝ → ℕ → ℝ, v 0 = f →
        (∀ k, ContinuousOn (fun t => v t k) (Icc 0 T)) →
        (∀ t ∈ Ioo 0 T, ∀ k, HasDerivAt (fun s => v s k) (-a k * v t k) t) →
        v T = u T) := by
  intro a
  let u := fun (t : ℝ) (k : ℕ) => f k * exp (-a k*t)
  have ha : ∀ k, 0 < a k := fun k => rpow_pos_of_pos (hp _) _
  refine ⟨u, by simp [u], ?_, ?_, ?_⟩
  · intro t k
    convert (((hasDerivAt_id' t).const_mul (-a k)).exp.const_mul (f k)) using 1
    simp only [u]
    ring
  · intro t ht
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k).le (sq_nonneg _))
      ?_ (hf.mul_right (1/t))
    intro k
    have e : a k * t ≤ exp (a k*t + a k*t) := by
      have := mul_pos (ha k) ht
      linarith [add_one_le_exp (a k*t + a k*t)]
    simp only [u, mul_pow, neg_mul, exp_neg, inv_pow, sq (exp _), ← exp_add]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) ht, one_mul]
    exact e
  · intro T hT v hv hc hd
    funext k
    simpa only [hv, u] using mode_unique (a := a k) hT (hc k) (fun t ht => hd t ht k)

#print axioms dirichlet_modes

end NonLocalLib.Application.E6Spectrum
