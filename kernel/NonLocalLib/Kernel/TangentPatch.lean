module
public import NonLocalLib.Kernel.PatchTolerance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straightening a surface by its continuous field of tangent planes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

/-- The secants in a sufficiently small neighborhood have small normal component. -/
structure Tangent (J : Set E) (N : E → E) : Prop where
  borel : MeasurableSet J
  unit : ∀ x ∈ J, ‖N x‖ = 1
  cont : ContinuousOn N J
  flat : ∀ x ∈ J, ∀ δ : ℝ, 0 < δ → ∃ U, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U ∩ J, ∀ z ∈ U ∩ J, |⟪N x,y-z⟫| ≤ δ * dist y z

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Tangent.restrict (h : Tangent J N) (hs : T ⊆ J) (hm : MeasurableSet T) :
    Tangent T N := by
  refine ⟨hm,fun x hx => h.unit x (hs hx),h.cont.mono hs,?_⟩
  intro x hx δ hd
  obtain ⟨U,ho,hx,hg⟩ := h.flat x (hs hx) δ hd
  exact ⟨U,ho,hx,fun y hy z hz => hg y ⟨hy.1,hs hy.2⟩ z ⟨hz.1,hs hz.2⟩⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Tangent.patch_at (h : Tangent J N) (hA : 1 < A) {x} (hx : x ∈ J)
    (ht : ⟪N x,e⟫ ≠ 0) : ∃ U, IsOpen U ∧ x ∈ U ∧ patch (U ∩ J) N e A := by
  have ha := zero_lt_one.trans hA
  have hb := abs_pos.mpr ht
  have hd : 0 < (1-1/A)*|⟪N x,e⟫| :=
    mul_pos (sub_pos.mpr ((div_lt_one ha).mpr hA)) hb
  obtain ⟨U,ho,hxU,hg⟩ := h.flat x hx _ hd
  have htend : Tendsto (fun y => |⟪N y,e⟫|) (𝓝[J] x) (𝓝 |⟪N x,e⟫|) :=
    ((h.cont x hx).inner continuousWithinAt_const).abs
  have htend' := htend.const_mul A
  have hlt : |⟪N x,e⟫| < A * |⟪N x,e⟫| := lt_mul_of_one_lt_left hb hA
  obtain ⟨V,hv,hxV,hc⟩ := mem_nhdsWithin.mp
    ((htend.eventually_lt_const hlt).and (htend'.eventually_const_lt hlt))
  refine ⟨U ∩ V,ho.inter hv,⟨hxU,hxV⟩,N x,h.unit x hx,ht,?_,?_⟩
  · exact fun y hy z hz => hg y ⟨hy.1.1,hy.2⟩ z ⟨hz.1.1,hz.2⟩
  intro y hy
  have hs := hc (show y ∈ V ∩ J from ⟨hy.1.2,hy.2⟩)
  exact ⟨hs.1.le,hs.2.le⟩

#print axioms Tangent.restrict
#print axioms Tangent.patch_at

end NonLocalLib.Kernel.Slicing
