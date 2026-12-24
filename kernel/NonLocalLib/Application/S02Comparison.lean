module

public import NonLocalLib.Application.S02Cutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# S02 · Inverse and twice-smoothed estimates for the physical equations

Exact Fourier Galerkin data have the Fourier coefficients of the load
on the retained modes. The same argument works with arbitrary finite
data. The constant mode is prescribed independently and cancels.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open NonLocalLib.Kernel.Symbol
open NonLocalLib.Kernel.Periodic

namespace NonLocalLib.Application.S02

attribute [local instance] period_pos

variable {ρ : ℝ → ℝ} {δ : ℝ}


def physicalNorm (u : Periodic) := √(2 * π) * ‖u‖

def finiteEquations (ρ : ℝ → ℝ) (δ : ℝ) (s : Finset ℤ) (f a b : ℤ → ℂ) : Prop :=
  (∀ x, Tendsto (physical ρ δ (polynomial s a) x) (𝓝[>] 0) (𝓝 (polynomial s f x))) ∧
  (∀ x : ℝ, negativeSecond (polynomial s b) x = polynomial s f (x : Circle2π))

theorem finite_solve (h : Normalized ρ) (hm : AntitoneOn ρ (Ioc (0:ℝ) 1)) (hd : 0 < δ)
    (s : Finset ℤ) (hs : (0:ℤ) ∉ s) (f : ℤ → ℂ) :
    ∃ a b, finiteEquations ρ δ s f a b := by
  refine ⟨fun n => f n / (eigen ρ δ n : ℂ), fun n => f n / (n:ℂ)^2, ?_, ?_⟩
  · intro x
    have lim := physical_limit h hd s (fun n => f n / (eigen ρ δ n : ℂ)) x
    have eq : diffusion ρ δ (polynomial s (fun n => f n / (eigen ρ δ n : ℂ))) x =
        polynomial s f x := by
      unfold polynomial
      rw [diffusion_sum h]
      apply Finset.sum_congr rfl
      intro n hn
      have ne := Complex.ofReal_ne_zero.mpr
        (h.eigen_pos hm hd (Int.cast_ne_zero.mpr (by rintro rfl; contradiction : n ≠ 0))).ne'
      rw [mul_div_cancel₀ _ ne]
    rwa [eq] at lim
  · intro x
    rw [negativeSecond_eq]
    apply Finset.sum_congr rfl
    intro n hn
    have ne : (n:ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; contradiction)
    simp only [mul_div_cancel₀ _ (pow_ne_zero 2 ne)]

-- claim: S02-lemma-1@1
/-- Lemma 1 and Remark 1. Solve the spatial equations with the
symmetric cutoff at physical distance ε. Characterize every solution
on the retained modes and give the uniform inverse bound, also for
orthogonal projection of an arbitrary square-integrable load. Both
norms are in the same unnormalized convention on a period of length 2π. -/
theorem finite_inverse (h : Normalized ρ) (hm : AntitoneOn ρ (Ioc (0:ℝ) 1)) (hd : 0 < δ)
    (s : Finset ℤ) (hs : (0:ℤ) ∉ s) :
    (∀ f, ∃ a b, finiteEquations ρ δ s f a b) ∧
    (∀ f a b, finiteEquations ρ δ s f a b →
      load s a = nonlocalSolution ρ δ s f ∧ load s b = localSolution s f ∧
      physicalNorm (load s a - load s b) ≤ δ ^ 2 / 2 * physicalNorm (load s f)) ∧
    (∀ f : Periodic, physicalNorm
      (nonlocalSolution ρ δ s (coeff f) - localSolution s (coeff f)) ≤
      δ ^ 2 / 2 * physicalNorm f) := by
  refine ⟨finite_solve h hm hd s hs, ?_, ?_⟩
  · intro f a b eq
    obtain ⟨e, g, bound⟩ := spatialComparison h hm hd s hs a b f
      (fun x => tendsto_nhds_unique (physical_limit h hd s a x) (eq.1 x)) eq.2
    refine ⟨e,g,?_⟩
    unfold physicalNorm
    rw [mul_left_comm (δ^2/2)]
    exact mul_le_mul_of_nonneg_left bound (sqrt_nonneg _)
  · intro f
    have proj : ‖load s (coeff f)‖ ≤ ‖f‖ :=
      NonLocalLib.Kernel.Spectral.partial_norm_le orthogonal (expansion f) s
    unfold physicalNorm
    rw [mul_left_comm (δ^2/2)]
    exact mul_le_mul_of_nonneg_left ((uniformSpectralError h hm hd s hs (coeff f)).trans
      (mul_le_mul_of_nonneg_left proj (by positivity))) (sqrt_nonneg _)

#print axioms finite_inverse

/-- Applying the negative local Laplacian twice gives the
difference of the two negative operators, with the local term first. -/
def twice (ρ : ℝ → ℝ) (δ : ℝ) (s : Finset ℤ) (f a : ℤ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto (fun ε =>
      negativeSecond (polynomial s f) x - physical ρ δ (polynomial s f) x ε)
    (𝓝[>] 0) (𝓝 (negativeSecond (polynomial s (fun n => (n : ℂ)^2 * a n)) x))

theorem twice_iff (h : Normalized ρ) (hd : 0 < δ) (s : Finset ℤ) (f a : ℤ → ℂ) :
    twice ρ δ s f a ↔
    ∀ x : ℝ, negativeSecond (polynomial s (fun n => (n:ℂ)^2 * a n)) x =
      negativeSecond (polynomial s f) x - diffusion ρ δ (polynomial s f) x := by
  have hlim (x : ℝ) := (tendsto_const_nhds (x := negativeSecond (polynomial s f) x)).sub
    (physical_limit h hd s f (x : Circle2π))
  exact ⟨fun sol x => tendsto_nhds_unique (sol x) (hlim x),
    fun sol x => by rw [sol x]; exact hlim x⟩

-- claim: S02-corollary-2@1
/-- Corollary 2. Construct the twice-inverted difference on every
mean-zero finite series and bound any solution. The difference uses
symmetric physical cutoffs. No separate integral of the potentially
singular profile is used. -/
theorem twice_bound (h : Normalized ρ) (hd : 0 < δ)
    (s : Finset ℤ) (hs : (0:ℤ) ∉ s) (f : ℤ → ℂ) :
    (∃ a, twice ρ δ s f a) ∧
    (∀ a, twice ρ δ s f a → physicalNorm (load s a) ≤
      δ ^ 2 / 12 * physicalNorm (load s f)) := by
  constructor
  · refine ⟨fun n => ((n:ℂ)^2 - (eigen ρ δ n : ℂ)) * f n / (n:ℂ)^4,
      (twice_iff h hd ..).mpr ?_⟩
    intro x
    rw [negativeSecond_eq, negativeSecond_eq]
    unfold polynomial
    rw [diffusion_sum h, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have ne : (n:ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; contradiction)
    dsimp only
    field_simp
  · intro a sol
    unfold physicalNorm
    rw [mul_left_comm (δ^2/12)]
    exact mul_le_mul_of_nonneg_left (spatialSmoothed h hd s hs a f
      ((twice_iff h hd ..).mp sol)) (sqrt_nonneg _)

#print axioms twice_bound

end NonLocalLib.Application.S02
