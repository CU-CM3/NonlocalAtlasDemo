module
public import NonLocalLib.Kernel.TraceBands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every genuine jump belongs to a uniform band at every positive tolerance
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
variable {i : BandIndex}
omit [BorelSpace F]

theorem RecordedTraces.in_band (hδ : 0 < δ) (hx : x ∈ J) : ∃ i, x ∈ R.band δ i := by
  obtain ⟨_,hne,hp,hm⟩ := R.data x hx
  have hs := dist_pos.mpr hne
  obtain ⟨s,hs0,hsp⟩ := exists_rat_btwn
    (show (0:ℝ) < dist (R.pos x) (R.neg x) / 3 by positivity)
  have ha := tolerance_pos E hδ hs0
  obtain ⟨p,hp0,hp'⟩ := hp.bounds ha
  obtain ⟨m,hm0,hm'⟩ := hm.bounds ha
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hp0 hm0)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt x (show 0 < (q:ℝ)/4 by positivity)
  obtain ⟨j,hj⟩ := (denseRange_denseSeq E).exists_dist_lt (R.N x) (show 0 < δ/4 by positivity)
  obtain ⟨l,hl⟩ := (denseRange_denseSeq F).exists_dist_lt (R.pos x) hs0
  have hl' : 2 * (s:ℝ) < dist (R.neg x) (denseSeq F l) := by
    linarith [dist_triangle_right (R.pos x) (R.neg x) (denseSeq F l)]
  exact ⟨(s,q,i,j,l),hx,hs0,hi,hj,hl,hl',
    fun r hr hr' => hp' r hr (hr'.trans (lt_min_iff.mp hq').1),
    fun r hr hr' => hm' r hr (hr'.trans (lt_min_iff.mp hq').2)⟩

theorem RecordedTraces.bands_cover (hδ : 0 < δ) : ⋃ i, R.band δ i = J :=
  Set.Subset.antisymm (iUnion_subset fun i => R.band_subset δ i)
    (fun _ hx => mem_iUnion.mpr (R.in_band hδ hx))

#print axioms RecordedTraces.in_band
#print axioms RecordedTraces.bands_cover

end NonLocalLib.Kernel.Slicing
