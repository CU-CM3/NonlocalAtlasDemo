module

public import NonLocalLib.Kernel.TimeScaling
import Mathlib.Tactic.Positivity

/-!
# E5 · Positive-time integrability and the sharp factor in (5.7)

The scaling comparison on p. 14 and the time-increment argument on
pp. 19–22 permit a direct Fatou estimate once the pointwise derivative
is available. For positive solutions one can instead differentiate the
power appearing in Proposition 5.3. The derivative is taken on a fixed
representative of the trajectory.
-/

public section
namespace NonLocalLib.Application.E5
open NonLocalLib.Kernel.TimeScaling MeasureTheory Real Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {S : ℝ → Lp ℝ 1 μ → Lp ℝ 1 μ} {f : Lp ℝ 1 μ} {u : ℝ → X → ℝ} {m t : ℝ}

-- archived version: E5-t5-4@2
/-- The full constant in (5.7) for m ≠ 1, from a homogeneous contractive
flow and a representative differentiable almost everywhere in space
at the specified time. The existence of that derivative and the
distributional trace argument are independent PDE steps. -/
theorem timeEstimate (H : Law S f m) (hm : m ≠ 1) (ht : 0 < t)
    (rep : ∀ s, u s =ᵐ[μ] S s f)
    {g : X → ℝ} (diff : ∀ᵐ x ∂μ, HasDerivAt (fun s => u s x) (g x) t) :
    Integrable g μ ∧ (∫ x, |g x| ∂μ) ≤ 2*‖f‖ / (|m-1| * t) :=
  derivative H hm ht rep diff

#print axioms timeEstimate

-- claim: E5-t2-3@1
/-- Positive-time integrability without assuming an integrable derivative
of u. Requires positivity at that time and almost everywhere pointwise
differentiability of the indicated power. Passage from weak regularity of
the power to these representatives is not proved. The linear case is excluded. -/
theorem powerDerivative (H : Law S f m) (hm : m ≠ 1) (ht : 0 < t)
    (rep : ∀ s, u s =ᵐ[μ] S s f)
    (pos : ∀ᵐ x ∂μ, 0 < u t x ∧ ∀ᶠ s in 𝓝 t, 0 ≤ u s x)
    (mp : 0 < m) {v : X → ℝ}
    (diff : ∀ᵐ x ∂μ, HasDerivAt (fun s => (u s x)^((m+1)/2)) (v x) t) :
    ∃ g : X → ℝ, Integrable g μ ∧ ∀ᵐ x ∂μ, HasDerivAt (fun s => u s x) (g x) t := by
  let p := (m+1)/2
  let g (x : X) := v x * p⁻¹ * (u t x ^ p) ^ (p⁻¹-1)
  have hp : 0 < p := by unfold p; positivity
  have dg : ∀ᵐ x ∂μ, HasDerivAt (fun s => u s x) (g x) t := by
    filter_upwards [pos,diff] with x hx hd
    have h := hd.rpow_const (p := p⁻¹) (Or.inl (rpow_pos_of_pos hx.1 _).ne')
    apply h.congr_of_eventuallyEq
    filter_upwards [hx.2] with s hs
    exact (rpow_rpow_inv hs hp.ne').symm
  exact ⟨g,(timeEstimate H hm ht rep dg).1,dg⟩

#print axioms powerDerivative

end NonLocalLib.Application.E5
