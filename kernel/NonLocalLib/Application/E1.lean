module

public import NonLocalLib.Kernel.Caccioppoli

/-!
# E1 · Positive and negative truncations

Di Castro, Kuusi and Palatucci (2016), Theorem 1.4, (1.8), PDF p. 3.
The measures may be taken as volume restricted to the ball and its
complement. Data includes the integrability of the test and a bound
on the exterior row integral wherever the cutoff is nonzero.
-/

public section
namespace NonLocalLib.Application.E1
open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.Caccioppoli
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [SFinite μ] [SFinite ν]
    {u φ : X → ℝ} {k : X → X → ℝ} {p B C : ℝ}

-- claim: E1-t1-4@1
/-- For all real p > 1, derive both Caccioppoli estimates with a tail
from the two weak identities at level t. Use a symmetric nonnegative
kernel and a nonnegative cutoff vanishing outside the ball. The test
identities, admissibility and integral finiteness are explicit inputs;
the Sobolev test approximation is not included. -/
theorem truncations (hp : 1 < p) (symm : ∀ x y, k y x = k x y) (t : ℝ)
    (plus : Data μ ν p (above u t) φ k k B) (minus : Data μ ν p (below u t) φ k k C)
    (pos : pairing μ ν k p u (multiplier p (above u t) φ) = 0)
    (neg : pairing μ ν k p u (multiplier p (below u t) φ) = 0) :
    Estimate μ p (above u t) φ k k B ∧ Estimate μ p (below u t) φ k k C := by
  have le : ∀ x y, k y x ≤ k x y := fun x y => (symm x y).le
  exact ⟨localize hp ⟨plus,fun _ _ => le_rfl,le⟩ (shift_above t pos.le),
    localize hp ⟨minus,fun _ _ => le_rfl,le⟩ (shift_below t neg.ge)⟩

#print axioms truncations

end NonLocalLib.Application.E1
