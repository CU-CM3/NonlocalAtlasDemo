module

public import NonLocalLib.Kernel.DoubleWell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# M1 · Two-level energy under a sufficient stabilizer condition

The cell area is a common positive multiplier. Absorb ε² into L.
All time levels are grid values. The first bound used below is
S ≤ 6A + 4. The printed (4.9) gives S ≤ 3A + 6, which implies
our sufficient condition when A ≥ 2/3. No assertion is made here
that (4.9) alone suffices at smaller A.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1TwoLevel
open NonLocalLib.Kernel.DoubleWell

/-- The local part of (4.8b), with z, x and y in chronological order. -/
def localTerm (A z x y : ℝ) :=
  A * (3*y/4 + z/4) + (3*x^3 - z^3)/2 - (A+1) * (3*x-z)/2

def pairEnergy (A x y : ℝ) := potential y + (3*A+2)/8 * (y-x)^2

/-- Retain both the sum and difference squares in the old and new
increments. The first hypothesis suffices for the difference square. -/
theorem scalarBalance (A z x y : ℝ)
    (h₁ : x^2 + z^2 + (x+z)^2 ≤ 6*A+4)
    (h₂ : x^2/2 + (y+x)^2/4 ≤ A) :
    pairEnergy A x y - pairEnergy A z x ≤
      localTerm A z x y * (y-x) + A * (y-x)^2 := by
  let S := x^2 + z^2 + (x+z)^2
  have hS : 0 ≤ S := by unfold S; positivity
  have e : localTerm A z x y * (y-x) + A * (y-x)^2 -
      (pairEnergy A x y - pairEnergy A z x) =
      (A - (x^2/2 + (y+x)^2/4)) * (y-x)^2 +
      S/16 * ((y-x)+(x-z))^2 + (6*A+4-S)/16 * ((y-x)-(x-z))^2 := by
    unfold localTerm pairEnergy potential S
    ring
  rw [← sub_nonneg, e]
  have h := sub_nonneg.mpr h₂
  have g : 0 ≤ 6*A+4-S := sub_nonneg.mpr h₁
  positivity

variable {ι : Type*} [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

def modified (A : ℝ) (z x : ι → ℝ) :=
  (∑ i, pairEnergy A (z i) (x i)) + dot (L x) x/2 + dot (L (x-z)) (x-z)/8

def chemical₂ (A : ℝ) (z x y : ι → ℝ) (i : ι) :=
  (3 * L y i + L z i)/4 + localTerm A (z i) (x i) (y i)

theorem quadraticBalance (symm : ∀ u v, dot (L u) v = dot (L v) u)
    (z x y : ι → ℝ) :
    dot (L y) y/2 - dot (L x) x/2 + dot (L (y-x)) (y-x)/8 -
      dot (L (x-z)) (x-z)/8 + dot (L ((y-x)-(x-z))) ((y-x)-(x-z))/8 =
      dot (fun i => (3 * L y i + L z i)/4) (y-x) := by
  have e : dot (L (y-x)) ((y-x)-(x-z)) =
      dot (L (y-x)) (y-x) - dot (L (x-z)) (y-x) := by
    rw [symm (x-z) (y-x)]
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have h : dot (fun i => (3 * L y i + L z i)/4) (y-x) =
      dot (L y) (y-x) - (dot (L (y-x)) (y-x) + dot (L (x-z)) (y-x))/4 := by
    simp only [dot, map_sub, Pi.sub_apply]
    rw [← Finset.sum_add_distrib, div_eq_mul_inv _ 4, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  linarith only [e, polarization L symm x y, polarization L symm (x-z) (y-x)]

-- claim: M1-result-4@2
/-- Theorem 4.4 with the additional condition A ≥ 2/3. From SSI2
and the two printed bounds (4.9), derive the two-level energy estimate
for a symmetric positive semidefinite L and a dissipative Laplacian.
Absorb ε² into L. This does not prove the claim for every admissible A
and the right side still allows energy growth. -/
theorem stabilized (Δ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ u v, dot (L u) v = dot (L v) u) (pos : ∀ u, 0 ≤ dot (L u) u)
    (neg : ∀ u, dot u (Δ u) ≤ 0) {τ A : ℝ} (hτ : 0 < τ) (hA : 2/3 ≤ A)
    (z x y : ι → ℝ)
    (h₁ : ∀ i, (x i ^ 2 + z i ^ 2 + (x i + z i)^2)/3 - 2 ≤ A)
    (h₂ : ∀ i, x i ^ 2/2 + (y i+x i)^2/4 ≤ A)
    (update : y - x = τ • Δ (chemical₂ L A z x y)) :
    modified L A x y ≤ modified L A z x + A * dot (y-x) (y-x) := by
  have hw : dot (chemical₂ L A z x y) (y-x) ≤ 0 := by
    rw [update]
    refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos hτ.le
      (neg (chemical₂ L A z x y)))
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have hsum : (∑ i, pairEnergy A (x i) (y i)) - (∑ i, pairEnergy A (z i) (x i)) ≤
      dot (chemical₂ L A z x y) (y-x) - dot (fun i => (3 * L y i + L z i)/4) (y-x) +
        A * dot (y-x) (y-x) := by
    unfold dot
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [chemical₂, Pi.sub_apply, add_mul, add_sub_cancel_left, ← sq]
    exact scalarBalance A (z i) (x i) (y i) (by linarith [h₁ i]) (h₂ i)
  unfold modified
  linarith only [hw, hsum, quadraticBalance L symm z x y, pos ((y-x)-(x-z))]
#print axioms stabilized

end NonLocalLib.Application.M1TwoLevel
