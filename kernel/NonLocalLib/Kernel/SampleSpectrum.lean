module

public import NonLocalLib.Kernel.LiftDistance
public import NonLocalLib.Kernel.ModeProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # From sampling and a continuum energy to a common Hilbert space -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology CellAverage VariationalSpectrum

open scoped RealInnerProductSpace ENNReal
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ} {F : ℕ → (X → ℝ) → ℝ} {G : (X → ℝ) → ℝ≥0∞}
    {S : Sampling μ ν ε}

def graphForm (S : Sampling μ ν ε) (F : ℕ → (X → ℝ) → ℝ) (n : ℕ) :
    Form (Lp ℝ 2 μ) (X → ℝ) where
  lift v := ((S.finite_mem n v).comp_measurePreserving (S.push n)).toLp (v ∘ S.move n)
  cost v := ENNReal.ofReal (F n v)

def limitForm (μ : Measure X) (G : (X → ℝ) → ℝ≥0∞) :
    Form (Lp ℝ 2 μ) {u : X → ℝ // MemLp u 2 μ} where
  lift u := u.property.toLp u.val
  cost u := G u.val

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] in
theorem graph_norm (S : Sampling μ ν ε) (F : ℕ → (X → ℝ) → ℝ) (n : ℕ) (v : X → ℝ) :
    ‖(graphForm S F n).lift v‖^2 = ∫ x, ‖v x‖^2 ∂ν n := by
  have h : MemLp v (↑(2:ℕ) : ℝ≥0∞) (ν n) := by simpa using S.finite_mem n v
  exact (norm_lift ((S.finite_mem n v).comp_measurePreserving (S.push n))).trans
    (Transport.norm_preserved (S.push n) h)

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] in
theorem SampleLimit.spectrum (A : SampleLimit 2 S F G) (B : SampleCompact 2 S F) :
    Converges (graphForm S F) (limitForm μ G) := by
  constructor
  · intro φ hφ v u ht
    exact A.below φ hφ u.val v (by simpa using u.property)
      (fun n => by simpa using S.finite_mem (φ n) (v n))
      ((lift_iff (fun n => (S.finite_mem (φ n) (v n)).comp_measurePreserving (S.push _))
        u.property).mp ht)
  · intro u
    obtain ⟨v,_,hv,he⟩ := A.recover u.val (by simpa using u.property)
    exact ⟨v,(lift_iff (fun n => (S.finite_mem n (v n)).comp_measurePreserving (S.push _))
      u.property).mpr hv,he⟩
  · intro φ hφ v C hC
    obtain ⟨ψ,u,hψ,hu,ht⟩ := B φ hφ v
      (fun n => by simpa using S.finite_mem (φ n) (v n)) (max 1 C) (by
        filter_upwards [hC] with n hn
        constructor
        · rw [← graph_norm S F,hn.1,one_pow]
          exact le_max_left _ _
        · apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ max 1 C by positivity)).mp
          exact hn.2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    have hu' : MemLp u 2 μ := by simpa using hu
    exact ⟨⟨u,hu'⟩,ψ,hψ,(lift_iff (fun n =>
      (S.finite_mem (φ (ψ n)) (v (ψ n))).comp_measurePreserving (S.push _)) hu').mpr ht⟩

#print axioms graph_norm
#print axioms SampleLimit.spectrum
end NonLocalLib.Kernel.RadialGraph
