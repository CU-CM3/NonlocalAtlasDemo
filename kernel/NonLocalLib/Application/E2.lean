module

public import NonLocalLib.Kernel.Caccioppoli

/-!
# E2 · One-sided weak tests for nonsymmetric kernels

Di Castro, Kuusi and Palatucci (2014), PDF p. 7, (2.9), (2.11) and
Remark 2.3. The two crossing directions need not have the same weight.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2
open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.Caccioppoli
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [SFinite μ] [SFinite ν]
    {u φ : X → ℝ} {k : X → X → ℝ} {p B C : ℝ}

def envelope (k : X → X → ℝ) (x y : X) := max (k x y) (k y x)

-- claim: E2-t2-2@1
/-- Theorem 2.2 and the one-sided extension. The original kernel
remains on the left. The cutoff and exterior bounds use the larger
of the two directional weights. For real p > 1 derive each truncated
estimate under its own subsolution or supersolution inequality.
The endpoint p = 1 and test-function density are outside this result. -/
theorem oneSided (hp : 1 < p) (t : ℝ) :
    (Data μ ν p (above u t) φ k (envelope k) B →
      pairing μ ν k p u (multiplier p (above u t) φ) ≤ 0 →
      Estimate μ p (above u t) φ k (envelope k) B) ∧
    (Data μ ν p (below u t) φ k (envelope k) C →
      0 ≤ pairing μ ν k p u (multiplier p (below u t) φ) →
      Estimate μ p (below u t) φ k (envelope k) C) := by
  have a : ∀ x y, k x y ≤ envelope k x y := fun _ _ => le_max_left _ _
  have b : ∀ x y, k y x ≤ envelope k x y := fun _ _ => le_max_right _ _
  exact ⟨fun d h => localize hp ⟨d,a,b⟩ (shift_above t h),
    fun d h => localize hp ⟨d,a,b⟩ (shift_below t h)⟩

#print axioms oneSided

end NonLocalLib.Application.E2
