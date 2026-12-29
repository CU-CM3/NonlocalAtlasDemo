module
public import NonLocalLib.Kernel.ObstacleLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The layer bound survives removal of a closed convex obstacle
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Pointwise
open Module NonLocalLib.Kernel.Slicing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U D G : Set E} {x y : E} {s r B : ℝ}

theorem ThinLayer.remove (hl : ThinLayer U B) (hb : Bornology.IsBounded U)
    (hc : Convex ℝ D) (hcl : IsClosed D) (hD : Bornology.IsBounded D)
    (hx : closedBall x r ⊆ D) (hr : 0 < r) :
    ∃ C : ℝ, ThinLayer (U \ D) C := by
  let A := 2 ^ finrank ℝ E * volume.real D
  have hA : 0 ≤ A := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hB := hl.1
  have hU : 0 ≤ volume.real U := ENNReal.toReal_nonneg
  refine ⟨B+A/r+volume.real U/r,by positivity,?_⟩
  intro ε hε
  rcases le_total ε r with he|he
  · obtain ⟨O,hO,hi,hvol⟩ := hl.2 ε hε
    obtain ⟨F,hF,hsub,hcst⟩ := obstacle_layer hc hcl hD hx hr (div_pos hε hr)
      ((div_le_one hr).mpr he)
    rw [div_mul_cancel₀ _ hr.ne'] at hsub
    refine ⟨O \ F,hO.sdiff hF,?_,?_⟩
    · intro z hz y hy
      exact ⟨hi z hz.1 hy,fun hyD => hz.2 (hsub y hyD
        (mem_closedBall.mpr (by rw [dist_comm]; exact hy)))⟩
    have hs : (U \ D) \ (O \ F) ⊆ (U \ O) ∪ (F \ D) := by
      intro z hz
      by_cases h : z ∈ O
      · exact .inr ⟨by by_contra hn; exact hz.2 ⟨h,hn⟩,hz.1.2⟩
      exact .inl ⟨hz.1.1,h⟩
    refine (measure_mono hs).trans ((measure_union_le _ _).trans
      ((add_le_add hvol hcst).trans ?_))
    change ENNReal.ofReal _ + ENNReal.ofReal (A * (ε/r)) ≤ _
    rw [← ENNReal.ofReal_add (mul_nonneg hB hε.le) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show A * (ε/r) = A/r*ε by ring]
    linarith [show 0 ≤ volume.real U/r*ε by positivity]
  refine ⟨∅,isOpen_empty,by simp,?_⟩
  rw [sdiff_empty]
  refine (measure_mono sdiff_subset).trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le hb.measure_lt_top.ne (by positivity)]
  change volume.real U ≤ _
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ volume.real U/r by positivity)
  rw [div_mul_cancel₀ _ hr.ne'] at ht
  linarith [show 0 ≤ B*ε by positivity, show 0 ≤ A/r*ε by positivity]

#print axioms ThinLayer.remove

end NonLocalLib.Kernel.SliceLimit
