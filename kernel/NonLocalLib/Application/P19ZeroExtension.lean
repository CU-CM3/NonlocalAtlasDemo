module
public import NonLocalLib.Application.P19ExteriorSplit
public import NonLocalLib.Application.P19PriceCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Intrinsic values and zero extensions of L² displacements
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
variable {x u₀ v₀ : SliceField U (Body d)}

theorem zero_rep (hU : IsOpen U) (hw : BoundedVersion x w M) :
    zeroOutside x =ᵐ[volume] w := by
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hw.2.2.2] with y hy
  by_cases h : y ∈ U
  · rw [zeroOutside,indicator_of_mem h,hy h]
  rw [zeroOutside,indicator_of_notMem h,hw.2.1 _ h]

theorem zero_charge (k : ℕ) (hU : IsOpen U) (hw : BoundedVersion x w M)
    (β : ℝ) (W : ℝ → ℝ) :
    boundaryCost k U (zeroOutside x) β W = boundaryCost k U w β W := by
  have he := zero_rep hU hw
  have h : jumpSet univ (zeroOutside x) = jumpSet univ w :=
    jumpSet_equal isOpen_univ (by simpa only [Measure.restrict_univ] using he)
  rw [boundaryCost,boundaryCost,h]

theorem body_lefm [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hM : 0 ≤ M) (hw : BoundedVersion x w M) :
    lefm k U (⇑x) a β W = price hq U W a β w :=
  (lefm_congr hw.2.2.2.symm).trans (lefm_price hd hk hq L hin hU hb hw.1 hM hw.2.2.1)

theorem zero_lefm [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hM : 0 ≤ M) (hw : BoundedVersion x w M) :
    lefm k O (zeroOutside x) a β W = price hq O W a β w :=
  (lefm_congr (ae_restrict_of_ae (zero_rep hU hw))).trans
    (lefm_price hd hk hq L hin hO hB hw.1 hM hw.2.2.1)

theorem split_extension [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    (hf : lefm k O (zeroOutside x) a β W < ∞) :
    lefm k O (zeroOutside x) a β W =
      lefm k U (⇑x) a β W + boundaryCost k U (zeroOutside x) β W := by
  rw [lefm_congr (ae_restrict_of_ae (zero_rep hU hw)),
    lefm_congr hw.2.2.2.symm, zero_charge k hU hw]
  rw [lefm_congr (ae_restrict_of_ae (zero_rep hU hw))] at hf
  exact split_lefm hd hk hq L hin hU hb hO hB hi hw.1 hM hw.2.2.1 hw.2.1 (sbd_of_lefm hf)

#print axioms zero_rep
#print axioms zero_charge
#print axioms body_lefm
#print axioms zero_lefm
#print axioms split_extension

end NonLocalLib.Application.P19.IntegralGeometry
