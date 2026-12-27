module

public import NonLocalLib.Application.P10StateBridge
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The product space is the completion in the sampled norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {Ω : Set X} [IsFiniteMeasure (m.restrict Ω)] {ε : ℕ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => m.restrict Ω


omit [ν.IsAddLeftInvariant] [m.IsAddHaarMeasure] [AddCommGroup Y]
    [IsTopologicalAddGroup Y] in
theorem inclusion_dense (hp : p ≠ ∞) :
    DenseRange (includeTest ν μ (p := p)) := by
  apply (BoundedContinuousFunction.toLp_denseRange ℝ (Measure.prod μ ν) ℝ hp).mono
  rintro _ ⟨f,rfl⟩
  let g : X → C(Y,ℝ) := f.toContinuousMap.curry
  have h : MemLp g p μ := by
    have hm : StronglyMeasurable g := f.toContinuousMap.curry.continuous.stronglyMeasurable
    apply (memLp_const ‖f‖).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun x =>
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => f.norm_coe_le_norm (x,y)
  refine ⟨h.toLp g,?_⟩
  apply Lp.ext
  apply (includeTest_apply ν _).trans
  apply EventuallyEq.trans _ (BoundedContinuousFunction.coeFn_toLp p (Measure.prod μ ν) ℝ f).symm
  exact (measurePreserving_fst (ν := ν)).quasiMeasurePreserving.ae h.coeFn_toLp |>.mono
    fun z hz => congrArg (fun a : C(Y,ℝ) => a z.2) hz

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [NormedSpace ℝ X]
    [MeasurableSpace Y] [BorelSpace Y] [AddCommGroup Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] in
theorem power_cont {b : ℝ} (hb : 0 < b) :
    ∃ F : C(Y,ℝ) → C(Y,ℝ), Continuous F ∧ ∀ u y, F u y = ‖u y‖ ^ b := by
  let F (u : C(Y,ℝ)) : C(Y,ℝ) :=
    ⟨fun y => ‖u y‖ ^ b, u.continuous.norm.rpow_const fun _ => Or.inr hb.le⟩
  refine ⟨F,?_,fun _ _ => rfl⟩
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.norm.rpow_const fun _ => Or.inr hb.le

omit [IsFiniteMeasure (m.restrict Ω)] in
theorem sampled_norm (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (P : Cell X Y) (hp : p ≠ ∞) (hΩ : MeasurableSet Ω)
    (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    (u : Lp C(Y,ℝ) p μ) : Tendsto (fun n => ‖reconstruct μ P (ε n) u‖)
      atTop (𝓝 ‖includeTest ν μ u‖) := by
  have hr := ENNReal.toReal_pos (index_pos p).ne' hp
  obtain ⟨F,hF,hx⟩ := power_cont (Y := Y) hr
  have hi : Integrable (fun x => F (u x)) μ := by
    refine ((Lp.memLp u).integrable_norm_rpow (index_pos p).ne' hp).mono'
      (hF.comp_stronglyMeasurable (Lp.stronglyMeasurable u)).aestronglyMeasurable ?_
    filter_upwards with x
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    rw [hx,Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((u x).norm_coe_le_norm _) hr.le
  have hlim : Tendsto (fun n => ‖reconstruct μ P (ε n) u‖ ^ p.toReal) atTop
      (𝓝 (‖includeTest ν μ u‖ ^ p.toReal)) := by
    rw [norm_power hp, integral_prod _ ((Lp.memLp (includeTest ν μ u)).integrable_norm_rpow
      (index_pos p).ne' hp)]
    have heq : (∫ x in Ω, ∫ y, ‖includeTest ν μ u (x,y)‖ ^ p.toReal ∂ν ∂m) =
        ∫ x in Ω, ∫ y, F (u x) y ∂ν ∂m := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod (includeTest_apply ν u)] with x hx'
      apply integral_congr_ae
      filter_upwards [hx'] with y hy
      rw [hy,hx]
    rw [heq]
    refine (average_on ν hΩ P hi he hε).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [norm_power hp]
    apply integral_congr_ae
    filter_upwards [reconstruct_coe μ P (ε n) u] with x hu
    rw [hu,hx]
  have ht := hlim.rpow_const (Or.inr (inv_nonneg.mpr hr.le))
  simpa only [Real.rpow_rpow_inv (norm_nonneg _) hr.ne'] using ht

/-- Geometry of a sequence of shrinking periodic cells. -/
structure Scales (Ω : Set X) (Y : Type*) [AddCommGroup Y] [TopologicalSpace Y] where
  P : Cell X Y
  openSet : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  e : ℕ → ℝ
  positive : ∀ n, 0 < e n
  vanish : Tendsto e atTop (𝓝 0)

def Scales.bridge (S : Scales Ω Y) (m : Measure X) [m.IsAddHaarMeasure]
    [IsFiniteMeasure (m.restrict Ω)] (ν : Measure Y) [IsProbabilityMeasure ν]
    [ν.IsAddLeftInvariant] (hp : p ≠ ∞) :
    Bridge (Lp C(Y,ℝ) p (m.restrict Ω)) (Lp ℝ p (m.restrict Ω))
      (Lp ℝ p ((m.restrict Ω).prod ν)) where
  sample n := reconstruct (m.restrict Ω) S.P (S.e n)
  contract n := reconstruct_norm (m.restrict Ω) S.P (S.e n)
  embed := includeTest ν (m.restrict Ω)
  dense := inclusion_dense hp
  limit := sampled_norm ν S.P hp S.openSet.measurableSet (fun n => (S.positive n).ne') S.vanish

end NonLocalLib.Application.P10.Periodic.State
