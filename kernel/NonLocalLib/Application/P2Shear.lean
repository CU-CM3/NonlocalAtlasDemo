module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P2Shear

/-- The three pairings from (109) and (110). Repeated indices count
with multiplicity, so a diagonal fourth moment is m/5. -/
def moment (m : ℝ) (i j k l : Fin 3) : ℝ :=
  m / 15 * ((if i = j ∧ k = l then 1 else 0) +
    (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0))

def quadratic (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (e : Fin 3 → Fin 3 → ℝ) :=
  ∑ i, ∑ j, e i j * ∑ k, ∑ l, C i j k l * e k l

theorem doubleContract (m : ℝ) (e : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    (∑ k, ∑ l, moment m i j k l * e k l) =
      m / 15 * ((if i = j then ∑ k, e k k else 0) + e i j + e j i) := by
  simp only [moment, mul_assoc, ← Finset.mul_sum, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, ite_and]
  simp [Finset.sum_ite_irrel]

-- claim: P2-result-7@1
/-- Equations (108)–(112). Given the spherical fourth moments (109)–(110)
and a nonzero symmetric trace-free strain, contract all indices and prove
that the energy matching condition is equivalent to α = 15μ/m. Neither
the small-strain expansion nor the radial quadrature is assumed exact
beyond the stated fourth-moment input. -/
theorem calibrate {m α μ : ℝ} (hm : 0 < m) (e : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, e i j = e j i) (ht : ∑ k, e k k = 0)
    (hne : 0 < ∑ i, ∑ j, e i j ^ 2) (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hC : ∀ i j k l, C i j k l = moment m i j k l) :
    α / 2 * quadratic C e = μ * (∑ i, ∑ j, e i j ^ 2) ↔ α = 15 * μ / m := by
  have eq : quadratic C e = (2*m / 15) * ∑ i, ∑ j, e i j ^ 2 := by
    unfold quadratic
    rw [show C = moment m from funext fun i => funext fun j =>
      funext fun k => funext fun l => hC i j k l, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [doubleContract, ht, ite_self, hs j i]
    ring
  rw [eq, ← mul_assoc, mul_left_inj' hne.ne', eq_div_iff hm.ne']
  constructor <;> intro h <;> linarith only [h]
#print axioms calibrate

end NonLocalLib.Application.P2Shear
