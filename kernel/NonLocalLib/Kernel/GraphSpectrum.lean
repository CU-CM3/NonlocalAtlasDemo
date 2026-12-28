module

public import NonLocalLib.Kernel.GraphConvergence
public import NonLocalLib.Kernel.SpectralScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The three spectral conclusions with their continuum normalization -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Module VariationalSpectrum GraphOperator

open scoped RealInnerProductSpace ENNReal
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ} {F : ℕ → (X → ℝ) → ℝ} {G : (X → ℝ) → ℝ≥0∞}
    {S : Sampling μ ν ε}
variable {C : Cloud S} {T : Matrices} {s : ℕ → ℝ} {b : ℝ} {k : ℕ}

/-- Results for every level and every orthonormal block at a common
continuum level. Vectors need not be continuously selected in n. -/
structure SpectralLimit {C : Cloud S} {T : Matrices} {s : ℕ → ℝ}
    (A : Represents C F T s) (U : (X → ℝ) → ℝ≥0∞) (a : ℝ) : Prop where
  values : ∀ k b, Level (limitForm μ U) k b →
    Tendsto (fun n => s n * A.value k n) atTop (𝓝 (a*b))
  vectors : ∀ k b, Level (limitForm μ U) k b →
    ∀ v : ℕ → X → ℝ, (∀ᶠ n in atTop, Eigenvector C T n (A.value k n) (v n)) →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (u : {u : X → ℝ // MemLp u 2 μ}) (ψ : ℕ → ℕ), StrictMono ψ ∧
        Mode (limitForm μ U) b u ∧
        Tendsto (fun n => CellAverage.error μ 2
          (v (φ (ψ n)) ∘ S.move (φ (ψ n))) u.val) atTop (𝓝 0)
  projections : ∀ (l : ℕ) (idx : Fin l → ℕ) (b : ℝ),
    (∀ i, Level (limitForm μ U) (idx i) b) →
    ∀ v : ℕ → Fin l → X → ℝ,
    (∀ i, ∀ᶠ n in atTop, Eigenvector C T n (A.value (idx i) n) (v n i)) →
    (∀ᶠ n in atTop, Orthonormal ℝ (fun i => coords (C.x n) (v n i))) →
    ∀ (E : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ E],
    (∀ u, Mode (limitForm μ U) b u → (limitForm μ U).lift u ∈ E) →
    finrank ℝ E = l → ∀ (x : ℕ → Lp ℝ 2 μ) (y : Lp ℝ 2 μ), Tendsto x atTop (𝓝 y) →
    Tendsto (fun n => ∑ i, ⟪(graphForm S F n).lift (v n i),x n⟫ •
      (graphForm S F n).lift (v n i)) atTop (𝓝 (E.starProjection y))

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] in
theorem Represents.scaled (A : Represents C F T s) (H : SampleLimit 2 S F G)
    (J : SampleCompact 2 S F) {U : (X → ℝ) → ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (he : ∀ y, G y = ENNReal.ofReal a * U y) : SpectralLimit A U a := by
  have hl (u) : (limitForm μ G).lift u = (limitForm μ U).lift u := rfl
  have hc (u) : (limitForm μ G).cost u = ENNReal.ofReal a * (limitForm μ U).cost u := he _
  constructor
  · exact fun _ _ B => (A.convergence H J (B.scale ha.le hl hc)).1
  · intro k b B v hv φ hφ
    obtain ⟨u,ψ,hψ,hu,ht⟩ := (A.convergence H J (B.scale ha.le hl hc)).2 v hv φ hφ
    exact ⟨u,ψ,hψ,hu.unscale ha hl hc,ht⟩
  · intro l idx b B v hv ho E _ hE hd x y hx
    exact A.block H J idx (fun i => (B i).scale ha.le hl hc) v hv ho E
      (fun u hu => hE u (hu.unscale ha hl hc)) (hd.trans (Fintype.card_fin l).symm) hx

#print axioms Represents.scaled
end NonLocalLib.Kernel.RadialGraph
