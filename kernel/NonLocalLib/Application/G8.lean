module

public import NonLocalLib.Kernel.Gamma

/-!
# G8 · Minimizers and hard constraints

A common-space model of the compactness argument in Appendix A and
Theorem 3.1. The retrieved arXiv v2 PDF has a different checksum from
the archived copy. No version verdict is transferred between the files.
-/

public section
namespace NonLocalLib.Application.G8
open NonLocalLib.Kernel.Gamma Filter Topology
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞} {u : ℕ → X}

-- claim: G8-ta-2@1
/-- Extended-valued model of Theorem A.2. Start from the standard
sequential Γ inequalities and precompact approximate minimizers.
Get existence of a finite minimizer, convergence of infima, and
optimality of every subsequential limit. The additive error may vary
with n but must tend to zero. -/
theorem minimum
    (lower : ∀ (w : ℕ → X) (x : X), Tendsto w atTop (𝓝 x) →
      G x ≤ liminf (fun n => F n (w n)) atTop)
    (upper : ∀ x, ∃ w : ℕ → X, Tendsto w atTop (𝓝 x) ∧
      limsup (fun n => F n (w n)) atTop ≤ G x)
    (finite : ∃ y, G y < ∞) {ε : ℕ → ℝ≥0∞} (ha : Approx F u ε) (hk : Precompact u) :
    (∃ x, G x < ∞ ∧ (∀ y, G x ≤ G y) ∧ Tendsto (value F) atTop (𝓝 (G x))) ∧
      ∀ z, Cluster u z → ∀ y, G z ≤ G y := by
  have h := of_sequences lower upper
  obtain ⟨x,hx⟩ := hk.cluster
  obtain ⟨y,hy⟩ := finite
  exact ⟨⟨x,(minimizer h ha hx y).trans_lt hy,minimizer h ha hx,values h ha hk hx⟩,
    fun _ hz => minimizer h ha hz⟩

#print axioms minimum

-- claim: G8-t3-1@1
/-- Deterministic step after fixing a sampling outcome. A unique
continuum minimizer forces convergence of the entire precompact
sequence of graph minimizers. Γ-convergence, compactness in the common
transport metric and weighted trace uniqueness remain inputs. -/
theorem graphLimit (h : Limit F G) (hk : Precompact u)
    (hm : ∀ n y, F n (u n) ≤ F n y)
    (x : X) (hu : ∀ y, (∀ z, G y ≤ G z) → y = x) :
    Tendsto u atTop (𝓝 x) := by
  have ha : Approx F u (fun _ => 0) :=
    ⟨tendsto_const_nhds, fun n => by rw [add_zero]; exact le_iInf (hm n)⟩
  exact hk.unique x fun y hy => hu y (minimizer h ha hy)

#print axioms graphLimit

end NonLocalLib.Application.G8
