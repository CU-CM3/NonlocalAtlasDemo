module

public import NonLocalLib.Application.H4FifthBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Fourier coefficients of the infinite modal expansion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}

namespace Represents

variable (b : Represents B φ)
include b

theorem scaled (n m : ℕ) (c : ℝ) :
    (∫ z, φ n z * (c * φ m z) ∂ν) = c * (if n=m then 1 else 0) := by
  have h := b.integral n (c • φ m)
  rw [map_smul,smul_eq_mul,b.orthogonal n m] at h
  exact h.symm

theorem series_test [SecondCountableTopology D] (n : ℕ)
    {g : C(D,ℝ)} {x : D → V} {c : ℕ → ℝ}
    (hx : Continuous x) (hg : ∀ z, total (x z) = g z)
    (he : ∀ m z, x z m = c m * φ m z) : coefficient B n g = c n := by
  have hp : Integrable (φ n) ν := (φ n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let y : V := ∫ z, φ n z • x z ∂ν
  have h (m : ℕ) : y m = c m * (if n=m then 1 else 0) := by
    change proj m (∫ z, φ n z • x z ∂ν) = _
    rw [pair_integral hp hx,← b.scaled n m (c m)]
    exact integral_congr_ae (Eventually.of_forall fun z => congrArg (φ n z * ·) (he m z))
  have htotal : total y = c n := by
    rw [← (total_series y).tsum_eq,tsum_eq_single n (fun m hm => by
      rw [h m,ite_eq_right (Ne.symm hm),mul_zero]),h n,ite_eq_left rfl,mul_one]
  rw [b.integral n]
  simp_rw [← hg]
  rw [← pair_integral hp hx]
  exact htotal

theorem test (μ : ℕ → ℝ) {c : ℕ → ℝ}
    (hf : ∀ m z, f m z = c m * φ m z) (n : ℕ) :
    EigenTest ν μ f (φ n) (fun z => -μ n * φ n z) := by
  intro m
  simp_rw [hf m, mul_assoc (-μ n),integral_const_mul,b.scaled n m]
  by_cases hm : n = m
  · subst m
    rfl
  simp only [ite_eq_right hm,mul_zero]

#print axioms series_test

end Represents
end Unique

end NonLocalLib.Application.H4.Fifth
