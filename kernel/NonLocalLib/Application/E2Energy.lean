module

public import NonLocalLib.Application.E3Transfer

/-!
# Di Castro, Kuusi and Palatucci (2014), PDF pp. 6–7

Apply the fractional Sobolev estimates in E12Energy to both
truncations. The row formulation permits exceptional null sets.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2Energy
open MeasureTheory Set NonLocalLib.Kernel.Caccioppoli NonLocalLib.Application.E12Energy
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {B Ω : Set E}
    {u φ : E → ℝ} {K : E → E → ℝ} {p s Λ : ℝ}
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

-- claim: E2-t2-2@2
/-- Theorem 2.2, equation (2.11), with p > 1. Begin with only
smooth compactly supported tests of the equation. The left hand side
retains K. Both error terms use the maximum of its two orientations. -/
theorem directional [Nontrivial E] (hB : IsOpen B) (hB' : μ B ≠ ⊤) (hi : B ⊆ Ω)
    (hp : 1 < p) (hs : s ∈ Ioo (0:ℝ) 1) (hu : Space μ p (order E s p) u)
    (hw : E3Transfer.SmoothWeak μ Ω K p u) (hk : Upper μ (order E s p) Λ K) (t : ℝ)
    (hn : ∀ x, 0 ≤ φ x) (hc : ContDiff ℝ 1 φ) (hf : HasCompactSupport φ)
    (ht : tsupport φ ⊆ B) :
    Conclusion μ B p (above u t) φ K (E2.envelope K) ∧
    Conclusion μ B p (below u t) φ K (E2.envelope K) := by
  have hloc : E3Transfer.SmoothWeak μ B K p u :=
    fun ζ h1 h2 h3 => hw ζ h1 h2 (h3.trans hi)
  have hw' : Weak μ B p (order E s p) K u :=
    fun _ hη h1 h2 _ => E3Transfer.transfer hB hp hu hk hloc hη h1 h2
  obtain ⟨h₁,h₂⟩ := both hB hB' (Set.Subset.refl B) hp hs hu hw' hk hk.envelope t hn hc hf ht
  refine ⟨conclude h₁.rows ?_,conclude h₂.rows ?_⟩
  · intro r hr
    exact (E2.oneSided (C := r) hp t).1 (h₁.data r hr) h₁.equation.le
  · intro r hr
    exact (E2.oneSided (B := r) hp t).2 (h₂.data r hr) h₂.equation.ge

#print axioms directional

end NonLocalLib.Application.E2Energy
