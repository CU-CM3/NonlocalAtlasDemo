module

public import NonLocalLib.Kernel.PhaseLimit
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology NonLocalLib.Kernel
open NonLocalLib.Kernel.Gamma NonLocalLib.Kernel.LocalFatou NonLocalLib.Kernel.PhaseLimit
open scoped ENNReal

namespace NonLocalLib.Application.F8

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {Ω : Set E} {W : ℝ → ℝ}

/-- Only convergence on the bounded domain and an increasing ball exhaustion
is used in the lower bound. No global L¹ condition is imposed. -/
def localConvergence (Ω : Set E) (v : ℕ → E → ℝ) (u : E → ℝ) : Prop :=
  L1On (volume.restrict Ω) v u ∧
    ∀ i : ℕ, L1On (volume.restrict (Metric.ball 0 (i : ℝ))) v u

-- claim: F8-t1-4@1
/-- Theorem 1.4, subcritical case and (1.3). Prove the sequential Γ-limit,
with the interior half-weight, full exterior cross term and the exact two-phase
constraint. Use measurable representatives bounded by one and a continuous real
extension of the potential with the prescribed wells on admissible values.
Convergence in the chosen state space must imply L¹ convergence on the domain
and on every bounded ball. This covers the lower bound and constant recovery
below one half. The critical and supercritical perimeter limits are separate. -/
theorem gammaSubcritical {X : Type*} [TopologicalSpace X] {s : ℝ} {ε : ℕ → ℝ}
    (hs : s ∈ Ioo 0 (1/2 : ℝ)) (hε : Tendsto ε atTop (𝓝[>] 0))
    (hΩ : MeasurableSet Ω) (hw : Wells W) (u : X → E → ℝ)
    (hm : ∀ x, Measurable (u x))
    (hb : ∀ x, ∀ᵐ z ∂volume.restrict Ω, |u x z| ≤ 1)
    (hconv : ∀ (v : ℕ → X) (x : X), Tendsto v atTop (𝓝 x) →
      localConvergence Ω (u ∘ v) (u x)) :
    let K := fun x => pairs volume (coefficient Ω s) (u x)
    let P := fun x => potential (volume.restrict Ω) W (u x)
    Limit (penalized K P (power s ε)) (constrained K P) ∧
      ∀ x, P x = 0 ↔ ∀ᵐ z ∂volume.restrict Ω, u x z = 1 ∨ u x z = -1 := by
  intro K P
  refine ⟨penalty_limit (power_tendsto hs.1 hε) ?_ ?_, fun x => potential_eq_zero hw (hm x) (hb x)⟩
  · intro v x hv
    exact pairs_lower_local (S := fun i : ℕ => Metric.ball (0 : E) (i : ℝ))
      (fun _ => measurableSet_ball)
      (fun _ _ h => Metric.ball_subset_ball (Nat.cast_le.mpr h))
      (Metric.iUnion_ball_nat _) (coefficient_measurable hΩ s) (hm x) (fun i => hm (v i))
      (hconv v x hv).2
  · intro v x hv
    exact potential_lower hw.continuous (fun i => hm (v i)) (hconv v x hv).1

#print axioms gammaSubcritical

-- claim: F8-t1-5@1
/-- Theorem 1.5, identification of the phase in (1.5). For a convergent interior
subsequence with bounded scaled potential and diverging coefficient, recover
a measurable set inside Ω and the signed indicator identity almost everywhere.
This part works for any of the three regimes once these bounds hold. It assumes
the L¹ subsequence, leaving its compactness, exterior data and the perimeter
minimality conclusions open. -/
theorem signedIndicator {v : ℕ → E → ℝ} {u : E → ℝ} {a : ℕ → ℝ≥0∞} {M : ℝ≥0∞}
    (hw : Wells W) (hΩ : MeasurableSet Ω) (hu : Measurable u)
    (hb : ∀ᵐ x ∂volume.restrict Ω, |u x| ≤ 1) (hv : ∀ n, Measurable (v n))
    (ha : Tendsto a atTop (𝓝 ∞)) (hm : M < ∞)
    (hp : ∀ n, a n * potential (volume.restrict Ω) W (v n) ≤ M)
    (h : L1On (volume.restrict Ω) v u) :
    ∃ D ⊆ Ω, MeasurableSet D ∧ ∀ᵐ x ∂volume.restrict Ω,
      u x = D.indicator (fun _ => (1 : ℝ)) x - Dᶜ.indicator (fun _ => (1 : ℝ)) x :=
  bounded_phase hw hΩ hu hb hv ha hm hp h

#print axioms signedIndicator

end NonLocalLib.Application.F8
