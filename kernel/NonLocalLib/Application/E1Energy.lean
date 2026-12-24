module

public import NonLocalLib.Application.E12Energy

/-!
# Di Castro, Kuusi and Palatucci (2016), PDF pp. 3–5

Apply the fractional Sobolev estimates in E12Energy to both
truncations. The row formulation permits exceptional null sets.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1Energy
open MeasureTheory Set NonLocalLib.Kernel.Caccioppoli NonLocalLib.Application.E12Energy
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {B Ω : Set E}
    {u φ : E → ℝ} {K : E → E → ℝ} {p s Λ : ℝ}
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

-- claim: E1-t1-4@1
/-- Theorem 1.4, equation (1.8), both signs and every real level.
The right hand side uses the ordinary support supremum if finite.
In all cases an a.e. uniform finite bound exists and every such bound
works. The ball may be any open subset of finite measure. -/
theorem caccioppoli [Nontrivial E] (hB : IsOpen B) (hB' : μ B ≠ ⊤) (hi : B ⊆ Ω)
    (hp : 1 < p) (hs : s ∈ Ioo (0:ℝ) 1) (hu : Space μ p (order E s p) u)
    (hw : Weak μ Ω p (order E s p) K u) (hk : Upper μ (order E s p) Λ K)
    (symm : ∀ x y, K y x = K x y) (t : ℝ)
    (hn : ∀ x, 0 ≤ φ x) (hc : ContDiff ℝ 1 φ) (hf : HasCompactSupport φ)
    (ht : tsupport φ ⊆ B) :
    Conclusion μ B p (above u t) φ K K ∧ Conclusion μ B p (below u t) φ K K := by
  obtain ⟨h₁,h₂⟩ := both hB hB' hi hp hs hu hw hk hk t hn hc hf ht
  obtain ⟨b,hb⟩ := h₁.rows.bound
  obtain ⟨c,hd⟩ := h₂.rows.bound
  refine ⟨conclude h₁.rows ?_,conclude h₂.rows ?_⟩
  · intro r hr
    exact (E1.truncations hp symm t (h₁.data r hr) (h₂.data c hd) h₁.equation h₂.equation).1
  · intro r hr
    exact (E1.truncations hp symm t (h₁.data b hb) (h₂.data r hr) h₁.equation h₂.equation).2

#print axioms caccioppoli

end NonLocalLib.Application.E1Energy
