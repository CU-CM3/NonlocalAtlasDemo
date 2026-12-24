module

public import NonLocalLib.Application.S02HighEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · A sufficient initial space for all three bounds

Take the H³ norm in periodic Fourier coordinates. On real fields
the exact convolution i−j+k=n is the cubic projection in (3.7).
The argument also works for the complex nonlinearity |u|²u.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S02.Allen

open MeasureTheory Real Set Filter Topology NonLocalLib.Kernel
open scoped ComplexConjugate RealInnerProductSpace
attribute [local instance] period_pos

local notation "μ" => (AddCircle.haarAddCircle (T := 2 * π))

def ThirdOrder (f : Periodic) := Summable (fun n => weight n * ‖coeff f n‖^2)
def initialSize (f : Periodic) := ∑' n, weight n * ‖coeff f n‖^2

variable {ε T : ℝ} {s : Finset ℤ} {f : Periodic} {a : ℝ → Coeff}

theorem projected_data (h3 : ThirdOrder f) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1)
    (init : ∀ n ∈ s, a 0 n = coeff f n) :
    mass s (a 0) ≤ 1 ∧ high s (a 0) ≤ initialSize f := by
  have norm : ‖f‖ ≤ 1 := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (f:=f) zero_le_one hf
  have le := pow_le_pow_left₀ (norm_nonneg _) ((Spectral.partial_norm_le
    orthogonal (expansion f) s).trans norm) 2
  rw [Spectral.norm_sq orthogonal, one_pow] at le
  have ident : mass s (a 0) = mass s (coeff f) :=
    Finset.sum_congr rfl fun n hn => by rw [init n hn]
  have same : high s (a 0) = high s (coeff f) :=
    Finset.sum_congr rfl fun n hn => by rw [init n hn]
  rw [ident,same]
  unfold ThirdOrder at h3
  exact ⟨le,h3.sum_le_tsum s fun n _ => pointCost_nn (coeff f) n⟩

-- claim: S02-theorem-4@2
/-- Theorem 4 with real periodic H³ initial data bounded by one.
For any cutoff the initial projection satisfies the energy bounds
with a common constant. The conclusions are the physical L² mass,
a uniform pointwise estimate and the integral of the physical
fourth-derivative norm, with explicit constants. -/
theorem regular_estimates (he : 0 < ε) (ht : 0 < T)
    (h3 : ThirdOrder f) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1)
    (p : Modes s T ε a) (init : ∀ n ∈ s, a 0 n = coeff f n) :
    let C := ceiling ε T (initialSize f)
    (∀ t ∈ Icc 0 T, physicalNorm (load s (a t)) ^ 2 ≤ 2 * π ∧
      ∀ x, ‖polynomial s (a t) x‖ ≤ √(2 * embed * C)) ∧
    (∫ r in (0:ℝ)..T, physicalNorm (diag s biharmonic (a r))) ≤
      √(2 * π) * (T + C / (2 * ε^2)) := by
  intro C
  obtain ⟨m,y⟩ := projected_data h3 hf init
  constructor
  · intro r hr
    rw [physical_mass]
    refine ⟨mul_le_of_le_one_right (by positivity) (p.mass_limit m hr),fun x => ?_⟩
    apply Real.le_sqrt_of_sq_le
    exact (sup_bound s (a r) x).trans (mul_le_mul_of_nonneg_left
      (p.point_bound he m y hr) (mul_nonneg (by norm_num) embed_nonneg))
  · simp only [physicalNorm]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (p.fourth_cost he m y ht.le) (Real.sqrt_nonneg _)

#print axioms regular_estimates

end NonLocalLib.Application.S02.Allen
