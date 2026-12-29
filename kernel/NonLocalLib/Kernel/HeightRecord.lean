module
public import NonLocalLib.Kernel.VerticalControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable height records for rising jumps on regular base points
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

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

open TopologicalSpace
variable {V : E → ℝ → ℝ} {a b c l u : ℝ}
variable {T : E → ℝ → Prop} {C : ℝ}

abbrev HeightIndex := ℚ × ℚ × ℚ × ℕ × ℕ × ℚ × ℚ

def heightRecord (V : E → ℝ → ℝ) (i : HeightIndex) (x : E) (t : ℝ) : Prop :=
  let a : ℝ := i.1
  let b : ℝ := i.2.1
  let s : ℝ := i.2.2.1
  let k : ℕ := i.2.2.2.1
  let n : ℕ := i.2.2.2.2.1
  let l : ℝ := i.2.2.2.2.2.1
  let u : ℝ := i.2.2.2.2.2.2
  a < t ∧ t < b ∧ 0 < s ∧ l < u ∧ dist x (denseSeq E n) < s/6 ∧ tracks V x a b s k ∧
    (∀ᵐ p ∂volume, p ∈ Ioo a t → V x p < l) ∧ (∀ᵐ p ∂volume, p ∈ Ioo t b → u < V x p)

theorem height_recorded (hg : atHeight V x t) (hr : rising (V x) t) :
    ∃ i : HeightIndex, heightRecord V i x t := by
  obtain ⟨a,b,s,K,ha,hb,hs,_,hh⟩ := hg
  obtain ⟨l,u,hl,hl',hu⟩ := hr
  obtain ⟨a',ha',hL⟩ := left_detect.mp hl'
  obtain ⟨b',hb',hU⟩ := right_detect.mp hu
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt ha ha')
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min hb hb')
  obtain ⟨z,hz,hz'⟩ := exists_rat_btwn hs
  obtain ⟨k,hk⟩ := exists_nat_gt K
  obtain ⟨n,hn⟩ := (denseRange_denseSeq E).exists_dist_lt x (show 0 < (z:ℝ)/6 by positivity)
  exact ⟨(q,r,z,k,n,l,u),hq',hr,hz,hl,hn,
    hh.restrict (le_max_left _ _ |>.trans hq.le) (hr'.le.trans (min_le_left _ _)) hz'.le hk.le,
    hL.mono fun _ h hp => h ⟨((le_max_right _ _).trans hq.le).trans_lt hp.1,hp.2⟩,
    hU.mono fun _ h hp => h ⟨hp.1,hp.2.trans_le (hr'.le.trans (min_le_right _ _))⟩⟩

#print axioms height_recorded

end NonLocalLib.Kernel.Slicing
