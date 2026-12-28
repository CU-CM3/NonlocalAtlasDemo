module

public import NonLocalLib.Application.I6FifthTrimCost
public import NonLocalLib.Application.I6FifthSumRays
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume bounds for a finite overlapping graph cover
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Facets
variable {α : Type*} [Fintype α] (V : Facets T α)

variable {δ L K : ℝ}

theorem lower {g : Plane d → ℝ} (hg : Continuous g) (hp : ∀ x, 0 ≤ g x)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hL : (Fintype.card α:ℝ) ≤ L) :
    Integrable (sample g) (V.rays δ) ∧
      δ * (∫ z, sample g z ∂V.rays δ) ≤ L * ∫ x, g x ∂baseVol T := by
  obtain ⟨hi,he⟩ := V.streams hg hδ.1.le
  refine ⟨hi,?_⟩
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hL (integral_nonneg hp))
  have ht : ∀ i, (∫ x in (V.S i).tube δ, g x) ≤ ∫ x, g x ∂baseVol T :=
    fun i => setIntegral_mono_set (hg.continuousOn.integrableOn_compact (compact_body T))
      (Eventually.of_forall hp) (Eventually.of_forall ((V.chart i).tube_sub hδ.2))
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i).trans_eq (by simp)

theorem cover_cost {g : Plane d → ℝ} (hg : Continuous g) (hp : ∀ x, 0 ≤ g x)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (b : Trim V K δ) (hk : 0 ≤ K) (hL : K ≤ L) :
    (∫ x, mask b.p δ x * g x ∂baseVol T) ≤ L * δ * ∫ z, sample g z ∂V.rays δ := by
  let f := fun i => ((V.S i).tube δ).indicator g
  have hi : ∀ i ∈ (Finset.univ : Finset α), Integrable (f i) (baseVol T) := by
    intro i _
    have hi : Integrable g (baseVol T) := hg.continuousOn.integrableOn_compact (compact_body T)
    exact hi.indicator ((V.S i).tube_compact δ).measurableSet
  have he : ∀ i, (∫ x, f i x ∂baseVol T) = ∫ x in (V.S i).tube δ, g x := by
    intro i
    have hm := ((V.S i).tube_compact δ).measurableSet
    rw [baseVol,integral_indicator hm,Measure.restrict_restrict hm,
      inter_eq_left.mpr (show (V.S i).tube δ ⊆ body T from (V.chart i).tube_sub hδ.2)]
  rw [mul_assoc,(V.streams hg hδ.1.le).2]
  simp_rw [← he]
  rw [← integral_finsetSum _ hi,← integral_const_mul]
  have hc : Continuous (fun x => mask b.p δ x * g x) := (Hub.mask_cont _ _).mul hg
  apply integral_mono_ae (hc.continuousOn.integrableOn_compact (compact_body T))
    ((integrable_finsetSum _ hi).const_mul _)
  filter_upwards [ae_restrict_mem (compact_body T).measurableSet] with x hx
  have hn : ∀ i ∈ (Finset.univ : Finset α), 0 ≤ f i x :=
    fun _ _ => Set.indicator_nonneg (fun y _ => hp y) _
  by_cases hm : mask b.p δ x = 0
  · rw [hm,zero_mul]
    exact mul_nonneg (hk.trans hL) (Finset.sum_nonneg hn)
  obtain ⟨i,hx'⟩ := mem_iUnion.mp (b.support x hx hm)
  have ha := Finset.single_le_sum hn (Finset.mem_univ i)
  have hb : f i x = g x := Set.indicator_of_mem hx' _
  rw [hb] at ha
  exact mul_le_mul ((b.cost x).trans hL) ha (hp x) (hk.trans hL)

#print axioms lower
#print axioms cover_cost

end Facets

end NonLocalLib.Application.I6.Graded.Fifth
