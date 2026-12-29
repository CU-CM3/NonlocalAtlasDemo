module
public import NonLocalLib.Kernel.DisjointTangent
public import NonLocalLib.Kernel.TraceTangentCover
public import NonLocalLib.Kernel.BandMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable rectifiability with the one-sided trace normal
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {b : F} {m y z : E} {a t : ℝ}

variable [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
variable {p q : F}
open TopologicalSpace
variable (R : RecordedTraces J u)

theorem RecordedTraces.oriented {k : ℕ} (hd : finrank ℝ E = k+1)
    (hu : Measurable u) (hi : Integrable u volume) : Oriented k J R.N := by
  let μ := surface k E
  let A := R.band (1/2)
  have hm (i) : MeasurableSet (A i) := R.band_borel hu _ i
  have hpiece (i) : ∃ C : ℕ → Set E, (∀ n, Tangent (C n) R.N) ∧
      (⋃ n, C n) ⊆ J ∧ μ ((J \ ⋃ n, C n) ∩ A i) = 0 := by
    let : IsFiniteMeasure (μ.restrict (A i)) :=
      isFiniteMeasure_restrict.mpr (R.band_mass hd hi i).ne
    obtain ⟨C,hc,hs,h0⟩ := R.tangent_pieces hu hi (μ.restrict (A i))
    rw [Measure.restrict_apply' (hm i)] at h0
    exact ⟨C,hc,hs,h0⟩
  choose C hc hs h0 using hpiece
  let V := fun p : BandIndex × ℕ => C p.1 p.2
  apply disjoint_tangent R.borel R.normal V (fun p => hc p.1 p.2)
    (iUnion_subset fun p => (subset_iUnion (C p.1) p.2).trans (hs p.1))
  apply measure_mono_null _ (measure_iUnion_null h0)
  rintro x ⟨hx,hn⟩
  obtain ⟨i,hxi⟩ := R.in_band (show (0:ℝ) < 1/2 by norm_num) hx
  refine mem_iUnion.mpr ⟨i,⟨hx,?_⟩,hxi⟩
  intro hh
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  exact hn (mem_iUnion.mpr ⟨(i,j),hj⟩)

#print axioms RecordedTraces.oriented

end NonLocalLib.Kernel.Slicing
