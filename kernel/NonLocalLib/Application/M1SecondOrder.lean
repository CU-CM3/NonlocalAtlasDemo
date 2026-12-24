module

public import NonLocalLib.Application.M1TwoLevel
public import NonLocalLib.Application.M1GridEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# M1 · A sufficient condition for Theorem 4.4

The sign of the discarded square on p. 13 need not follow from the
printed first bound (4.9). Retain the other squares in the scalar
balance and use the previous bound or the initialization when needed.
All grid operators here are those of the periodic Fourier discretization.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1.Periodic.Grid

open NonLocalLib.Kernel.DoubleWell NonLocalLib.Application.M1TwoLevel

variable {M N : ℕ} [NeZero M] [NeZero N]
    (m : Grid M N) {ε τ A : ℝ}

/-- The modified discrete energy on p. 11, arguments in time order. -/
def twoLevel (ε A : ℝ) (z x : Field M N) :=
  m.gridEnergy ε x + ε ^ 2 / 8 * m.pairing (m.diffusion (x - z)) (x - z) +
    (3 * A + 2) / 8 * m.pairing (x - z) (x - z)

private theorem areaTwoLevel (z x : Field M N) :
    m.twoLevel ε A z x = m.area * modified (m.scaled ε) A z x := by
  have sum : (∑ i, pairEnergy A (z i) (x i)) =
      (∑ i, potential (x i)) + (3 * A + 2) / 8 * dot (x - z) (x - z) := by
    simp only [pairEnergy, Finset.sum_add_distrib, dot, Pi.sub_apply, sq, Finset.mul_sum]
  rw [twoLevel, m.energy_formula, modified, sum, m.scaled_dot (x - z)]
  unfold pairing energy
  ring

private theorem chemicalSSI2 (z x y : Field M N) :
    m.stiffness ε A ((3 / 4 : ℝ) • y + (1 / 4 : ℝ) • z) + explicit₂ A z x =
      chemical₂ (m.scaled ε) A z x y := by
  funext i
  simp only [stiffness, explicit₂, chemical₂, localTerm, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, Pi.smul_apply,
    smul_eq_mul, Pi.add_apply]
  ring

private theorem oneStep (ht : 0 < τ) (z x y : Field M N)
    (hs : ∀ i, x i ^ 2 + z i ^ 2 + (x i + z i) ^ 2 ≤ 6 * A + 4)
    (hd : ∀ i, x i ^ 2 / 2 + (y i + x i) ^ 2 / 4 ≤ A)
    (update : m.SSI2 τ ε A z x y) :
    m.twoLevel ε A x y ≤ m.twoLevel ε A z x + A * m.pairing (y - x) (y - x) := by
  let L := m.scaled ε
  have dissip : dot (chemical₂ L A z x y) (y - x) ≤ 0 := by
    rw [SSI2, m.chemicalSSI2] at update
    rw [update]
    refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos ht.le
      (m.laplacian_negative (chemical₂ L A z x y)))
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have balance :
      (∑ i, pairEnergy A (x i) (y i)) - (∑ i, pairEnergy A (z i) (x i)) ≤
      dot (chemical₂ L A z x y) (y - x) - dot (fun i => (3 * L y i + L z i) / 4) (y - x) +
        A * dot (y - x) (y - x) := by
    unfold dot
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [chemical₂, Pi.sub_apply, add_mul, add_sub_cancel_left, ← sq]
    exact scalarBalance A (z i) (x i) (y i) (hs i) (hd i)
  have bound : modified L A x y ≤ modified L A z x + A * dot (y - x) (y - x) := by
    have pos : 0 ≤ dot (L ((y - x) - (x - z))) ((y - x) - (x - z)) :=
      m.scaled_positive _
    unfold modified
    linarith only [dissip, balance, quadraticBalance L m.scaled_symmetric z x y, pos]
  rw [m.areaTwoLevel, m.areaTwoLevel, pairing, mul_left_comm A m.area, ← mul_add]
  exact mul_le_mul_of_nonneg_left bound m.area_pos.le

-- claim: M1-result-4@2
/-- Repaired Theorem 4.4, (4.8)–(4.12), pp. 10–13. For fixed A
and (4.9) throughout the sequence, it suffices that either A ≥ 2/3
or the first pair satisfies the startup stability bound (4.5). No
threshold 2/3 is needed in the latter case. The increment on the
right is positive or zero and is retained. -/
theorem secondOrderBound (ht : 0 < τ) (k : ℕ) (u : ℕ → Field M N)
    (extra : 2 / 3 ≤ A ∨
      ∀ i, u 0 i ^ 2 / 2 + (u 1 i + u 0 i) ^ 2 / 4 - 1 / 2 ≤ A)
    (first : ∀ n < k, ∀ i,
      (u (n+1) i ^ 2 + u n i ^ 2 + (u (n+1) i + u n i) ^ 2) / 3 - 2 ≤ A)
    (second : ∀ n < k, ∀ i, u (n+1) i ^ 2 / 2 +
      (u (n+2) i + u (n+1) i) ^ 2 / 4 ≤ A)
    (step : ∀ n < k, m.SSI2 τ ε A (u n) (u (n+1)) (u (n+2))) :
    ∀ n < k, m.twoLevel ε A (u (n+1)) (u (n+2)) ≤
      m.twoLevel ε A (u n) (u (n+1)) +
        A * m.pairing (u (n+2) - u (n+1)) (u (n+2) - u (n+1)) := by
  intro n hn
  refine m.oneStep ht _ _ _ ?_ (second n hn) (step n hn)
  intro i
  rcases extra with hA | init
  · linarith only [hA, first n hn i]
  have previous : u n i ^ 2 / 2 + (u (n+1) i + u n i) ^ 2 / 4 - 1 / 2 ≤ A := by
    cases n with
    | zero => exact init i
    | succ j =>
      have hp : j < k := lt_trans (Nat.lt_succ_self _) hn
      linarith only [second j hp i]
  linarith only [previous, second n hn i, sq_nonneg (u n i),
    sq_nonneg (u (n+2) i + u (n+1) i)]

#print axioms secondOrderBound

end NonLocalLib.Application.M1.Periodic.Grid
