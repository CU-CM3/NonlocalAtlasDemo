module

public import NonLocalLib.Kernel.GraphLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Spectral consequences on an outcome satisfying the transport bounds -/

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

/-- Discrete eigenpairs use the unscaled graph operator. -/
def Eigenvector (C : Cloud S) (T : Matrices) (n : ℕ) (a : ℝ) (v : X → ℝ) : Prop :=
  ‖coords (C.x n) v‖ = 1 ∧ T n (coords (C.x n) v) = a • coords (C.x n) v

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] in
theorem Represents.convergence (A : Represents C F T s) (H : SampleLimit 2 S F G)
    (J : SampleCompact 2 S F) (B : Level (limitForm μ G) k b) :
    Tendsto (fun n => s n * A.value k n) atTop (𝓝 b) ∧
    ∀ (v : ℕ → X → ℝ), (∀ᶠ n in atTop, Eigenvector C T n (A.value k n) (v n)) →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (u : {u : X → ℝ // MemLp u 2 μ}) (ψ : ℕ → ℕ), StrictMono ψ ∧
        Mode (limitForm μ G) b u ∧
        Tendsto (fun n => CellAverage.error μ 2
          (v (φ (ψ n)) ∘ S.move (φ (ψ n))) u.val) atTop (𝓝 0) := by
  have V := H.spectrum J
  have hr := V.levels B (A.level k)
  refine ⟨hr,fun v hv φ hφ => ?_⟩
  have hm := hv.mono fun _ h => A.mode h.1 h.2
  have ht := hφ.tendsto_atTop
  obtain ⟨u,ψ,hψ,hu,he⟩ := V.mode_compact hφ (v ∘ φ) (ht.eventually hm) (hr.comp ht)
  exact ⟨u,ψ,hψ,hu,(lift_iff (fun n =>
    (S.finite_mem (φ (ψ n)) (v (φ (ψ n)))).comp_measurePreserving (S.push _)) u.property).mp he⟩

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] in
theorem Represents.block {I : Type*} [Fintype I] (A : Represents C F T s)
    (H : SampleLimit 2 S F G) (J : SampleCompact 2 S F)
    (idx : I → ℕ) (B : ∀ i, Level (limitForm μ G) (idx i) b)
    (v : ℕ → I → X → ℝ)
    (hv : ∀ i, ∀ᶠ n in atTop, Eigenvector C T n (A.value (idx i) n) (v n i))
    (ho : ∀ᶠ n in atTop, Orthonormal ℝ (fun i => coords (C.x n) (v n i)))
    (E : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ E]
    (he : ∀ u, Mode (limitForm μ G) b u → (limitForm μ G).lift u ∈ E)
    (hd : finrank ℝ E = Fintype.card I)
    {x : ℕ → Lp ℝ 2 μ} {y : Lp ℝ 2 μ} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => ∑ i, ⟪(graphForm S F n).lift (v n i),x n⟫ •
      (graphForm S F n).lift (v n i)) atTop (𝓝 (E.starProjection y)) := by
  have V := H.spectrum J
  refine V.projection (v := v) (val := fun n i => s n * A.value (idx i) n)
    (fun i => (hv i).mono fun _ h => A.mode h.1 h.2)
    (fun i => V.levels (B i) (A.level _)) ?_ he hd hx
  filter_upwards [ho] with n hn
  obtain ⟨D,hD⟩ := exists_embedding (coords_onto (C.inj n)) (graph_inner S F (C.push n))
  simp_rw [hD]
  exact hn.comp_linearIsometry D

#print axioms Represents.convergence
#print axioms Represents.block
end NonLocalLib.Kernel.RadialGraph
