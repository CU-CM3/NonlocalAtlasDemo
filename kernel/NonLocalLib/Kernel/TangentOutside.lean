module
public import NonLocalLib.Kernel.BandGeometry
public import NonLocalLib.Kernel.BandCover
public import NonLocalLib.Kernel.SimultaneousOpen
public import NonLocalLib.Kernel.OrientedCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A tangent chart after removing arbitrarily little mass for any finite Borel measure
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

theorem RecordedTraces.tangent_outside (hu : Measurable u) (hi : Integrable u volume)
    (μ : Measure E) [IsFiniteMeasure μ] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ G : Set E, MeasurableSet G ∧ μ G < ε ∧ Tangent (J \ G) R.N := by
  let g := fun p : ℚ × BandIndex => R.band p.1 p.2
  obtain ⟨G,hm,hsmall,hg⟩ := simultaneous_open (f := g)
    (fun i => R.band_borel hu _ _) hε μ
  have hloc (x : E) (hx : x ∈ J \ G) (a : ℝ) (ha : 0 < a) :
      ∃ (q : ℚ) (i : BandIndex) (V : Set E), (0:ℝ) < q ∧ (q:ℝ) < a ∧ (q:ℝ) ≤ 1 ∧
      IsOpen V ∧ x ∈ V ∧ x ∈ R.band q i ∧ V ∩ (J \ G) ⊆ R.band q i := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min ha zero_lt_one)
    obtain ⟨i,hxi⟩ := R.in_band hq hx.1
    obtain ⟨V,hV,hs,ht⟩ := hg (q,i)
    exact ⟨q,i,V,hq,(lt_min_iff.mp hq').1,(lt_min_iff.mp hq').2.le,hV,hs hxi,hxi,
      fun _ hy => ht ⟨hy.1,hy.2.2⟩⟩
  refine ⟨G,hm,hsmall,R.borel.diff hm,fun x hx => (R.data x hx.1).1,?_,?_⟩
  · intro x hx
    apply Metric.tendsto_nhds.mpr
    intro a ha
    obtain ⟨q,i,V,hq,hq',_,hV,hxV,hxi,hs⟩ := hloc x hx a ha
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hxV),self_mem_nhdsWithin] with y hy hy'
    rw [dist_eq_norm]
    exact (R.band_normal (hs ⟨hy,hy'⟩) hxi).trans_lt (by linarith)
  · intro x hx a ha
    obtain ⟨q,i,V,hq,hq',hl,hV,hxV,hxi,hs⟩ := hloc x hx a ha
    exact ⟨V,hV,hxV,fun y hy z hz => (R.band_flat hi hq hl hxi (hs hz) (hs hy)).trans
      (mul_le_mul_of_nonneg_right hq'.le dist_nonneg)⟩

#print axioms RecordedTraces.tangent_outside

end NonLocalLib.Kernel.Slicing
