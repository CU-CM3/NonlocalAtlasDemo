module

public import NonLocalLib.Application.S15GreenMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · Periodic Green series on continuous data

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), pp. 618–620.
https://doi.org/10.1093/imanum/dry011

Theorem 4.2 and equation (4.4), pp. 619–620. We specify the adjusted
version using the mass-minus-convolution operator of Section 4.1 and
continuous mean-zero data. This removes point-evaluation ambiguity.
Coordinates on the unit torus correspond to physical coordinates
divided by 2π. The density is relative to normalized Haar measure,
including the change of volume so that its mass is preserved.

The series converges in the norm of the continuous dual. Its sum is
integration against an actual signed measure. A separate assertion
tracks the factor two in the convention of equation (1.2).
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Periodic
open MeasureTheory Set Filter Topology

open UnitAddTorus
open scoped ENNReal

local instance cellHaarMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Kernel

variable (k : Kernel d)

def rawIterate : ℕ → Field d → Field d
  | 0, f => f
  | n+1, f => rawIterate n (k.raw f)

lemma coefficient_closed (y : Cell d) (n : ℕ) (f : Field d) :
    k.coefficient y n f =
      (k.rawIterate n f y - average (k.rawIterate n f)) / k.mass^(n+1) := by
  induction n generalizing f with
  | zero => rw [initial, rawIterate, pow_one]
  | succ n ih =>
    rw [recurrence, ih, rawIterate, pow_succ k.mass (n+1)]
    ring

-- claim: S15-result-6@2
/-- Periodic Green series with Section 4.1 normalization. In the formula
for the coefficients each convolution is transferred to the test function
by evenness. Convergence is in dual norm. The measure gives the unique
mean-zero solution pointwise on continuous mean-zero sources. -/
theorem greenSeries (y : Cell d) :
    (∀ f x, k.raw f x = ∫ t, k.density t * f (x+t) ∂law d) ∧
    (∀ n f, k.coefficient y n f =
      (k.rawIterate n f y - average (k.rawIterate n f)) / k.mass^(n+1)) ∧
    HasSum (k.coefficient y) (k.green y) ∧
    Integrable (k.regular y) (law d) ∧
    k.greenMeasure y =
      VectorMeasure.dirac y k.mass⁻¹ + (law d).withDensityᵥ (k.regular y) ∧
    (∀ f : Field d, (k.greenMeasure y).Integrable f ∧
      (∫ᵛ x, f x ∂<•k.greenMeasure y) = k.green y f) ∧
    (∀ c, k.green y (constant c) = 0) ∧
    (∀ f, k.green y (k.laplace f) = f y - average f) ∧
    (∀ f : Field d, average f = 0 →
      (average (k.solve f) = 0 ∧ k.laplace (k.solve f) = f) ∧
      ∀ u : Field d, average u = 0 → k.laplace u = f →
        u = k.solve f ∧ u y = ∫ᵛ x, f x ∂<•k.greenMeasure y) := by
  refine ⟨k.raw_adjoint, k.coefficient_closed y, k.green_sum y,
    k.regular_integrable y, rfl, fun f => ⟨k.green_integrable y f, k.integrate_green y f⟩,
    k.green_zero_mean y, k.green_identity y, ?_⟩
  intro f hf
  refine ⟨⟨k.average_solve f, k.solves hf⟩, ?_⟩
  intro u hu he
  exact ⟨k.unique hu he, by rw [k.unique hu he, k.integrate_green, k.pairing]⟩

-- claim: S15-result-6@2
/-- With the doubled operator of equation (1.2), the inverse and the
Green pairing have one half of their Section 4.1 values. -/
theorem doubled (y : Cell d) (f : Field d) (hf : average f = 0) :
    let u := (1/2 : ℝ) • k.solve f
    average u = 0 ∧ (2 : ℝ) • k.laplace u = f ∧
      u y = (∫ᵛ x, f x ∂<•k.greenMeasure y) / 2 ∧
      ∀ v : Field d, average v = 0 → (2 : ℝ) • k.laplace v = f → v = u := by
  dsimp only
  refine ⟨by rw [map_smul, average_solve, smul_zero], ?_, ?_, ?_⟩
  · rw [map_smul, smul_smul, k.solves hf]
    norm_num
  · rw [smul_apply, smul_eq_mul, integrate_green, pairing]
    ring
  · intro v hv he
    have h : (2 : ℝ) • v = k.solve f :=
      k.unique (by rw [map_smul, hv, smul_zero]) (by rw [map_smul, he])
    rw [← h, smul_smul]
    norm_num

#print axioms greenSeries
#print axioms doubled

end Kernel
end NonLocalLib.Application.S15.Periodic
