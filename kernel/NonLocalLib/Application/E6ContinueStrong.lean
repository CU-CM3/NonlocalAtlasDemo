module

public import NonLocalLib.Application.E6ContinueDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Full positive-time regularity and existence in the jump form

For every prescribed positive time the solution has an L∞(L¹)
velocity on the whole remaining ray. Power gradients are interpreted
in the completion of the compact smooth gradients. The coefficient c
in the symmetric jump measure is half the normalization of (1.3).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Distribution
open E6TimePairing Density Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {κ : Measure (E × E)} {m a b : ℝ}
    {U : ℝ≥0 → Lp ℝ 1 μ} {f : Lp ℝ 1 μ} {G : ℝ → Energy κ}
    {η : ℝ → ℝ} {ψ : E → ℝ} {P : Energy κ}

/-- Definitions 3.1 and 6.1 with the squared homogeneous seminorm
expressed by the symmetric jump form. -/
structure IsStrong (μ : Measure E) (κ : Measure (E × E)) (m : ℝ)
    (f : Lp ℝ 1 μ) (U : ℝ≥0 → Lp ℝ 1 μ) : Prop extends Form μ κ m f U where
  completion : ∀ᵐ t : ℝ, 0 < t → ∃ P, Power κ m (U t.toNNReal) P ∧
    P ∈ (Density.core κ).topologicalClosure
  velocity : ∀ a : ℝ, 0 < a → HasVelocity μ a (fun t => U t.toNNReal)

variable [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] {σ c : ℝ}

-- claim: E6-t8-1@1
/-- Theorem 8.1, arXiv:1104.0306v1, p. 23. The proof by comparison
with the implicit scheme does not need the additional Radon assumption.
Here U is an arbitrary weak solution. -/
theorem strong_of_form (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (h : Form μ (jumps μ σ c) m f U) :
    IsStrong μ (jumps μ σ c) m f U := by
  refine ⟨h,?_,?_⟩
  · obtain ⟨G,hG,_⟩ := h.energy
    filter_upwards [hG] with t ht ht'
    exact ⟨G t,ht ht',Density.completion hσ hc hm (L1.integrable_coeFn _) (ht ht')⟩
  · intro a ha
    obtain ⟨_,h'⟩ := h.regular hσ hc hm ha
    exact h'.velocity

-- claim: E6-t8-3@1
/-- Theorem 8.3, arXiv:1104.0306v1, p. 27. Both branches of the
initial-data hypothesis are included, for all m > 0 and 0 < σ < 2. -/
theorem exists_strong (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (f : Lp ℝ 1 μ) (hf : Admissible μ m σ f) :
    ∃ U, IsStrong μ (jumps μ σ c) m f U := by
  obtain ⟨U,hU⟩ := existence hσ hc hm f hf
  exact ⟨U,strong_of_form hσ hc hm (from_weak hU.1)⟩

#print axioms strong_of_form
#print axioms exists_strong

end Distribution

end NonLocalLib.Application.E6Continue
