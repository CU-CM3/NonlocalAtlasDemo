module

public import NonLocalLib.Kernel.Periodic
public import NonLocalLib.Application.S02Fourier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Link the spatial equations to the finite-mode estimates in S02

All collocation identities below are pointwise statements for trigonometric
polynomials on the entire circle. The comparison norm is the actual L² norm.
No expansion into separate unweighted integrals of a singular profile is made.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S02
open MeasureTheory Filter Real NonLocalLib.Kernel NonLocalLib.Kernel.Symbol

local instance positivePeriod : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev Circle2π := AddCircle (2 * π)

def polynomial (s : Finset ℤ) (f : ℤ → ℂ) (x : Circle2π) : ℂ :=
  ∑ n ∈ s, f n * AddCircle.fourier n x

def multiplierD (f : ℤ → ℂ) (n : ℤ) := f n * (Complex.I * (n : ℂ))

def negativeSecond (v : Circle2π → ℂ) (x : ℝ) : ℂ :=
  -deriv (deriv (fun t : ℝ => v (t : Circle2π))) x

/-- Relate pointwise finite series to their normalized L² representatives. -/
theorem representative (s : Finset ℤ) (f : ℤ → ℂ) :
    (load s f : Circle2π → ℂ) =ᵐ[AddCircle.haarAddCircle] polynomial s f := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [load, Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    have ha := Lp.coeFn_add (f i • wave i) (load s f)
    have hs := Lp.coeFn_smul (f i) (wave i)
    have hw : (wave i : Circle2π → ℂ) =ᵐ[AddCircle.haarAddCircle] AddCircle.fourier i :=
      AddCircle.coeFn_fourierLp 2 i
    filter_upwards [ha, hs, hw, ih] with x ha' hs' hw' ih'
    have he : load (insert i s) f = f i • wave i + load s f := by
      unfold load
      rw [Finset.sum_insert hi]
    rw [he, ha', Pi.add_apply, hs', Pi.smul_apply, hw', ih', smul_eq_mul]
    simp only [polynomial, Finset.sum_insert hi]

theorem coefficients {s : Finset ℤ} {f g : ℤ → ℂ}
    (h : ∀ x, polynomial s f x = polynomial s g x) :
    ∀ i ∈ s, f i = g i := by
  have hl : load s f = load s g := by
    apply Lp.ext
    exact (representative s f).trans ((EventuallyEq.of_eq (funext h)).trans
      (representative s g).symm)
  have hz : (∑ n ∈ s, (f n - g n) • wave n) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hl
  have hnorm := Spectral.norm_sq orthogonal s (fun n => f n - g n)
  rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hnorm
  intro i hi
  have hh := Finset.single_le_sum (f := fun n => ‖f n - g n‖ ^ 2)
    (fun _ _ => sq_nonneg _) hi
  rw [← hnorm] at hh
  have hzero := le_antisymm hh (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

theorem derivative (s : Finset ℤ) (f : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => polynomial s f (t : Circle2π))
      (polynomial s (multiplierD f) (x : Circle2π)) x := by
  apply HasDerivAt.fun_sum (A := fun n (t : ℝ) => f n * AddCircle.fourier n (t : Circle2π))
  intro n _
  have h := (AddCircle.hasDerivAt_fourier (2 * π) n x).const_mul (f n)
  convert h using 1
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold multiplierD
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp

theorem negativeSecond_eq (s : Finset ℤ) (f : ℤ → ℂ) (x : ℝ) :
    negativeSecond (polynomial s f) x =
      polynomial s (fun n => (n : ℂ) ^ 2 * f n) (x : Circle2π) := by
  have deriv_eq (g : ℤ → ℂ) :
      deriv (fun y : ℝ => polynomial s g (y : Circle2π)) =
        fun y : ℝ => polynomial s (multiplierD g) (y : Circle2π) :=
    funext fun y => (derivative s g y).deriv
  rw [negativeSecond, deriv_eq, deriv_eq]
  unfold polynomial
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold multiplierD
  have h := Complex.I_sq
  ring_nf
  rw [h]
  ring


/-- A spatial equation for an entire trigonometric polynomial separates
into modes by uniqueness in L². -/
theorem nonlocalModes {ρ : ℝ → ℝ} (H : Normalized ρ) (δ : ℝ) {s : Finset ℤ}
    {a f : ℤ → ℂ}
    (sol : ∀ x, NonLocalLib.Kernel.Periodic.diffusion ρ δ (polynomial s a) x = polynomial s f x) :
    ∀ n ∈ s, (eigen ρ δ n : ℂ) * a n = f n := by
  apply coefficients (f := fun n => (eigen ρ δ n : ℂ) * a n) (g := f)
  intro x
  exact (NonLocalLib.Kernel.Periodic.diffusion_sum H δ s a x).symm.trans (sol x)

theorem localModes {s : Finset ℤ} {a f : ℤ → ℂ}
    (sol : ∀ x : ℝ, negativeSecond (polynomial s a) x = polynomial s f (x : Circle2π)) :
    ∀ n ∈ s, (n : ℂ) ^ 2 * a n = f n := by
  apply coefficients (f := fun n => (n : ℂ) ^ 2 * a n) (g := f)
  intro x
  induction x using Quotient.inductionOn with
  | h x => exact (negativeSecond_eq s a x).symm.trans (sol x)

-- claim: S02-lemma-1@1
/-- For any two mean-zero trigonometric polynomials solving the spatial
equations, derive the coefficient representation and the uniform estimate
in normalized L². The nonlocal operator is expressed in paired, rescaled
coordinates on the positive unit interval. Relating this convention to the
paper's singular integral and its norm convention requires a separate review. -/
theorem spatialComparison {ρ : ℝ → ℝ} (H : Normalized ρ)
    (hρ : AntitoneOn ρ (Set.Ioc (0 : ℝ) 1)) {δ : ℝ} (hδ : 0 < δ)
    (s : Finset ℤ) (h0 : (0 : ℤ) ∉ s) (a b f : ℤ → ℂ)
    (ha : ∀ x, NonLocalLib.Kernel.Periodic.diffusion ρ δ (polynomial s a) x = polynomial s f x)
    (hb : ∀ x : ℝ, negativeSecond (polynomial s b) x = polynomial s f (x : Circle2π)) :
    load s a = nonlocalSolution ρ δ s f ∧ load s b = localSolution s f ∧
      ‖load s a - load s b‖ ≤ δ ^ 2 / 2 * ‖load s f‖ := by
  have ea : load s a = nonlocalSolution ρ δ s f := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; contradiction)
    have he := Complex.ofReal_ne_zero.mpr (H.eigen_pos hρ hδ hn0).ne'
    rw [← nonlocalModes H δ ha n hn, Complex.ofReal_div, Complex.ofReal_one,
      ← mul_assoc, one_div, inv_mul_cancel₀ he, one_mul]
  have eb : load s b = localSolution s f := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; contradiction)
    rw [← localModes hb n hn, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_intCast, ← mul_assoc, one_div,
      inv_mul_cancel₀ (pow_ne_zero _ hn0), one_mul]
  refine ⟨ea, eb, ?_⟩
  rw [ea, eb]
  exact uniformSpectralError H hρ hδ s h0 f
#print axioms spatialComparison

-- claim: S02-corollary-2@1
/-- Derive the smoothed difference bound from the spatial action of both
operators on every mode. The fourth-order local multiplier represents two
applications of the negative second derivative. This uses the same paired
coordinate convention as spatialComparison. -/
theorem spatialSmoothed {ρ : ℝ → ℝ} (H : Normalized ρ)
    {δ : ℝ} (hδ : 0 < δ) (s : Finset ℤ) (h0 : (0 : ℤ) ∉ s) (a f : ℤ → ℂ)
    (sol : ∀ x : ℝ, negativeSecond (polynomial s (fun n => (n : ℂ) ^ 2 * a n)) x =
      negativeSecond (polynomial s f) x -
      NonLocalLib.Kernel.Periodic.diffusion ρ δ (polynomial s f) (x : Circle2π)) :
    ‖load s a‖ ≤ δ ^ 2 / 12 * ‖load s f‖ := by
  have hp := localModes (s := s) (a := fun n => (n : ℂ) ^ 2 * a n)
    (f := fun n => ((n : ℂ) ^ 2 - (eigen ρ δ n : ℂ)) * f n) (by
      intro x
      rw [sol, negativeSecond_eq]
      unfold polynomial
      rw [NonLocalLib.Kernel.Periodic.diffusion_sum H, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      ring)
  have he : load s a = Spectral.apply s wave f
      (fun n => ((n : ℝ) ^ 2 - eigen ρ δ n) / (n : ℝ) ^ 4) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; contradiction)
    congr 1
    push_cast
    rw [div_mul_eq_mul_div, ← hp n hn]
    field_simp
  rw [he]
  exact smoothedDifference H hδ s h0 f
#print axioms spatialSmoothed

end NonLocalLib.Application.S02
