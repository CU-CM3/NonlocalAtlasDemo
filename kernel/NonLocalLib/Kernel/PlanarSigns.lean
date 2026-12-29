module
public import NonLocalLib.Kernel.PlanarFaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accounting for orientation and multiple facets on a line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing.Faces
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K : Set E}
variable {ι : Type*}
variable [MeasurableSpace E] (P : Faces K ι)

def orientation (r : ℝ) : ℝ := if 0 < r then 1 else if r < 0 then -1 else 0

def readFace (e : E) (f : E → ℝ) (i : ι) (z : Screen e) :=
  orientation ⟪P.n i,e⟫ * (P.piece i).indicator f (crossing e (P.n i) (P.level i) z)

theorem on_line (he : ‖e‖ = 1)
    (z : Screen e)
    (hh : sInf (chord K e z) < sSup (chord K e z))
    (f : E → ℝ) (i : ι)
    (ht : ∀ t : ℝ, point e z t ∈ P.piece i → ⟪P.n i,e⟫ ≠ 0) :
    P.readFace e f i z =
      (P.piece i).indicator f (point e z (sInf (chord K e z))) -
      (P.piece i).indicator f (point e z (sSup (chord K e z))) := by
  let a := sInf (chord K e z)
  let b := sSup (chord K e z)
  have hneq : point e z a ≠ point e z b :=
    (isometry_point he z).injective.ne hh.ne
  have hx (r : ℝ) (hr : point e z r ∈ P.piece i) :
      crossing e (P.n i) (P.level i) z = point e z r :=
    unique_hit (ht r hr) z (P.plane i _ hr)
  unfold readFace
  by_cases ha : point e z a ∈ P.piece i
  · have hd : 0 < ⟪P.n i,e⟫ := by
      rcases (ht a ha).lt_or_gt with h|h
      · have hh' := P.high i z h (by rw [hx a ha];exact ha)
        exact (hneq ((hx a ha).symm.trans hh')).elim
      exact h
    have hb : point e z b ∉ P.piece i :=
      fun h => hneq ((hx a ha).symm.trans (hx b h))
    rw [hx a ha,indicator_of_notMem hb,sub_zero,orientation,ite_eq_left hd,one_mul]
  rw [indicator_of_notMem ha,zero_sub]
  by_cases hb : point e z b ∈ P.piece i
  · have hd : ⟪P.n i,e⟫ < 0 := by
      rcases (ht b hb).lt_or_gt with h|h
      · exact h
      have hh' := P.low i z h (by rw [hx b hb];exact hb)
      exact (hneq (hh'.symm.trans (hx b hb))).elim
    rw [hx b hb,orientation,ite_eq_right (not_lt.mpr hd.le),ite_eq_left hd,neg_one_mul]
  rw [indicator_of_notMem hb,neg_zero]
  rcases lt_trichotomy 0 ⟪P.n i,e⟫ with h|h|h
  · exact mul_eq_zero_of_right _ (indicator_of_notMem (fun h' => ha ((P.low i z h h') ▸ h')) _)
  · simp [orientation,← h]
  exact mul_eq_zero_of_right _ (indicator_of_notMem (fun h' => hb ((P.high i z h h') ▸ h')) _)

variable [Fintype ι]

theorem total (x : E) (hx : x ∈ frontier K) (f : E → ℝ) :
    ∑ i, (P.piece i).indicator f x = f x := by
  obtain ⟨i,hi,hj⟩ := P.cover x hx
  rw [Finset.sum_eq_single i,indicator_of_mem hi]
  · exact fun j _ h => indicator_of_notMem (fun hx' => h (hj j hx')) _
  · simp

#print axioms on_line
#print axioms total

end NonLocalLib.Kernel.Slicing.Faces
