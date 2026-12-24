module

public import NonLocalLib.Application.M1GridUpdates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M1 · SSI1 energy decay on the rectangular Fourier grid

Du, Ju, Li and Qiao (2018), §4.1, Theorem 4.2, PDF p. 9.
This is the energy monotonicity assertion with (4.5).
The quadratic contribution in the energy includes ε² as in (4.3).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1.Periodic
open NonLocalLib.Kernel.DoubleWell
variable {M N : ℕ} [NeZero M] [NeZero N]

namespace Grid
variable (m : Grid M N) {ε τ A : ℝ}

lemma area_total : m.area * Fintype.card (Site M N) = 4*m.X*m.Y := by
  change m.area * (Fintype.card (ZMod M × ZMod N):ℝ) = _
  rw [area, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]
  have hp : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hq : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp
  ring

lemma scaled_dot (x y : Field M N) :
    dot (m.scaled ε x) y = ε^2 * dot (m.diffusion x) y := by
  simp only [scaled, dot, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

lemma scaled_symmetric (x y : Field M N) :
    dot (m.scaled ε x) y = dot (m.scaled ε y) x := by
  rw [m.scaled_dot,m.scaled_dot,m.diffusion_symmetric]

lemma scaled_positive (x : Field M N) : 0 ≤ dot (m.scaled ε x) x := by
  rw [m.scaled_dot]
  exact mul_nonneg (sq_nonneg _) (m.diffusion_positive x)

/-- Equation (4.3), with |Ω| = 4XY. -/
def gridEnergy (ε : ℝ) (x : Field M N) :=
  m.pairing (x*x) (x*x) / 4 - m.pairing x x / 2 + (4*m.X*m.Y) / 4 +
    ε^2 / 2 * m.pairing (m.diffusion x) x

lemma energy_formula (x : Field M N) :
    m.gridEnergy ε x = m.area * energy (m.scaled ε) x := by
  have he : ∑ i, potential (x i) =
      dot (x*x) (x*x) / 4 - dot x x / 2 + (Fintype.card (Site M N):ℝ) / 4 := by
    have hc : (Fintype.card (Site M N):ℝ) = ∑ _i : Site M N, (1:ℝ) := by simp
    rw [dot,dot,hc,Finset.sum_div,Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply,potential]
    ring
  rw [gridEnergy,← m.area_total,energy,he,m.scaled_dot]
  unfold pairing
  ring

lemma chemical_eq (x y : Field M N) :
    m.stiffness ε A y + explicit₁ A x = chemical (m.scaled ε) A x y := by
  funext i
  simp only [stiffness, explicit₁, chemical, Pi.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- claim: M1-result-1@1
/-- Energy decay for an arbitrary positive step subject to the
state-dependent inequality at each node. -/
theorem firstOrderDecay (ht : 0 < τ) (x y : Field M N)
    (ha : ∀ i, x i ^ 2 / 2 + (y i + x i) ^ 2 / 4 - 1 / 2 ≤ A)
    (hu : m.SSI1 τ ε A x y) :
    m.gridEnergy ε y ≤ m.gridEnergy ε x := by
  rw [m.energy_formula,m.energy_formula]
  rw [SSI1,m.chemical_eq] at hu
  exact mul_le_mul_of_nonneg_left
    (energySSI1 (m.scaled ε) m.laplacian m.scaled_symmetric m.scaled_positive
      m.laplacian_negative ht x y ha hu) m.area_pos.le

#print axioms energy_formula
#print axioms firstOrderDecay

end Grid
end NonLocalLib.Application.M1.Periodic
