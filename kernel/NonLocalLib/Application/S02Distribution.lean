module

public import NonLocalLib.Application.S02Cutoff
public import NonLocalLib.Application.S02Regularity
import Mathlib.Tactic.Positivity

/-!
# S02 · Power-law equation and weak periodic steady states

Sobolev spaces of any real order are expressed by the weighted square
sum of the Fourier coefficients of a periodic distribution. For the
linear equation we construct the solution at the given mean. For the
nonlinear equation we derive the Fourier identities by testing against
trigonometric polynomials and using the physical principal values.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open NonLocalLib.Kernel.Symbol
open NonLocalLib.Kernel.Periodic

namespace NonLocalLib.Application.S02

attribute [local instance] period_pos

variable {ρ : ℝ → ℝ} {δ : ℝ}


open NonLocalLib.Kernel.PowerProfile NonLocalLib.Kernel.FourierWeight
open scoped ContDiff

variable {α : ℝ}

abbrev harmonic (n : ℤ) := (AddCircle.fourier n : Circle2π → ℂ)

theorem single_mode (h : Normalized ρ) (hd : 0 < δ) (n : ℤ) (x : Circle2π) :
    Tendsto (physical ρ δ (harmonic n) x) (𝓝[>] 0)
      (𝓝 ((eigen ρ δ n : ℂ) * harmonic n x)) := by
  have eq : polynomial {n} (fun _ => 1) = harmonic n := by
    ext t
    simp [polynomial, harmonic]
  have hlim := physical_limit h hd {n} (fun _ => 1) x
  rw [eq] at hlim
  unfold harmonic at *
  rwa [diffusion_wave] at hlim

/-- Periodic distribution equation in Fourier coordinates. Each probe
uses the physical principal value acting on the corresponding harmonic,
rather than a prescribed lower bound on its eigenvalue. -/
def distribution (α δ : ℝ) (a f : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, ∀ x, Tendsto
    (fun ε => physical (density α) δ (harmonic n) x ε * a n)
    (𝓝[>] 0) (𝓝 (f n * harmonic n x))

theorem coordinates (ha' : α < 3) (hd : 0 < δ) (a f : ℤ → ℂ) :
    distribution α δ a f ↔ ∀ n : ℤ, (eigen (density α) δ n : ℂ) * a n = f n := by
  constructor
  · intro eq n
    have h := tendsto_nhds_unique
      ((single_mode (normalized ha') hd n 0).mul_const (a n)) (eq n 0)
    simpa [harmonic, AddCircle.fourier_apply] using h
  · intro he n x
    have h := (single_mode (normalized ha') hd n x).mul_const (a n)
    rwa [mul_right_comm, he n] at h

-- claim: S02-lemma-3@1
/-- Lemma 3, pp. 1905–1906. For any Sobolev order, compatible data
and prescribed mean, there is a unique periodic Fourier solution.
Testing the physical operator on all harmonics yields the equation
on coefficients. Its regularity gain includes the endpoint α = 1. -/
theorem power_solution (ha : 0 < α) (ha' : α < 3) (hd : 0 < δ)
    {s : ℝ} (f : ℤ → ℂ) (hf : Sobolev s f) (meanZero : f 0 = 0) (m : ℂ) :
    ∃ a : ℤ → ℂ, a 0 = m ∧ distribution α δ a f ∧
      Sobolev (s + max 0 (α - 1)) a ∧
      ∀ b : ℤ → ℂ, b 0 = m → distribution α δ b f → b = a := by
  let a := fun n : ℤ => if n = 0 then m else f n / (eigen (density α) δ n : ℂ)
  have nz (n : ℤ) (hn : n ≠ 0) : (eigen (density α) δ n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((normalized ha').eigen_pos (decreasing ha ha') hd
      (Int.cast_ne_zero.mpr hn)).ne'
  have eq (n : ℤ) : (eigen (density α) δ n : ℂ) * a n = f n := by
    by_cases hn : n = 0
    · simp [hn, eigen, half, mode, gap, meanZero]
    · simp [a, hn, mul_div_cancel₀ _ (nz n hn)]
  refine ⟨a, by simp [a], (coordinates ha' hd ..).mpr eq,
    regularity ha ha' hd hf (fun n _ => eq n), ?_⟩
  intro b hb h
  ext n
  by_cases hn : n = 0
  · simp [hn, hb, a]
  · exact mul_left_cancel₀ (nz n hn) (((coordinates ha' hd ..).mp h n).trans (eq n).symm)

#print axioms power_solution

/-- Transposed steady equation tested on finite Fourier series.
The test operator is specified by its physical symmetric cutoff. -/
def weakSteady (α δ ε : ℝ) (u : Periodic) : Prop :=
  ∀ (s : Finset ℤ) (f : ℤ → ℂ) (L : Circle2π → ℂ),
    (∀ x, Tendsto (physical (density α) δ (polynomial s f) x) (𝓝[>] 0) (𝓝 (L x))) →
    (ε:ℂ)^2 * (∫ x, L x * u x ∂AddCircle.haarAddCircle) =
      ∫ x, polynomial s f x * (u x - (u x)^3) ∂AddCircle.haarAddCircle

-- claim: S02-case-III-IV@1
/-- Section 4.4, cases III–IV. Test the bounded weak steady state
against a single harmonic and identify its equation. The continuous
representative exists above 3/2. At and above 2 it is smooth. These
claims concern representatives of the periodic function. -/
theorem weak_regularity (ha : 3/2 < α) (ha' : α < 3) (hd : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (u : Periodic) {B : ℝ}
    (bound : ∀ᵐ x ∂AddCircle.haarAddCircle, ‖u x‖ ≤ B) (he : weakSteady α δ ε u) :
    ∃ v : Circle2π → ℂ, Continuous v ∧ v =ᵐ[AddCircle.haarAddCircle] (u : Circle2π → ℂ) ∧
      (2 ≤ α → ContDiff ℝ ∞ (fun x : ℝ => v (x : Circle2π))) := by
  apply NonLocalLib.Application.S02Regularity.steady ha ha' hd hε u bound
  intro n _
  have h := he {-n} (fun _ => 1)
    (fun x => (eigen (density α) δ (-n : ℤ) : ℂ) * harmonic (-n) x)
    (fun x => by
      have q : polynomial {-n} (fun _ => 1) = harmonic (-n) := by
        ext t
        simp [polynomial, harmonic]
      rw [q]
      exact single_mode (normalized ha') hd (-n) x)
  have same : eigen (density α) δ (-n : ℤ) = eigen (density α) δ n := by
    simp [eigen]
  simp only [same, polynomial, Finset.sum_singleton, one_mul, harmonic,
    mul_assoc, integral_const_mul] at h
  simpa only [AddCircle.fourierCoeff, smul_eq_mul] using h

#print axioms weak_regularity

end NonLocalLib.Application.S02
