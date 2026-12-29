module
public import NonLocalLib.Kernel.SectionLift
public import NonLocalLib.Kernel.SliceRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every finite-jump weak derivative with an L¹ density gives the local primitive formulation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {t : ℝ}

theorem finite_on_count (s : Finset ℝ) (f : ℝ → ℝ) :
    IntegrableOn f (↑s) Measure.count := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert,← singleton_union,integrableOn_union]
    refine ⟨?_,ih⟩
    have hh : IntegrableOn (fun _ => f a) {a} Measure.count :=
      integrableOn_const (by rw [Measure.count_singleton]; norm_num)
    exact hh.congr_fun (by simp) (measurableSet_singleton _)

theorem finite_count_sum (s : Finset ℝ) (f : ℝ → ℝ) :
    (∫ t in (↑s : Set ℝ), f t ∂Measure.count) = ∑ t ∈ s, f t := by
  rw [setIntegral_finset s (finite_on_count s f)]
  simp [measureReal_def]

theorem masked_pair (ho : IsOpen U) (f g : ℝ → ℝ) :
    (∫ t, U.indicator f t * g t) = ∫ t in U, f t * g t := by
  rw [← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ U <;> simp [ht]

theorem special_of_weak (ho : IsOpen U) (hw : IntegrableOn w U)
    (R : Derivative U w) (hg : IntegrableOn (fun x => R.g x) U) :
    SpecialLine U (↑R.J) w (U.indicator (fun x => R.g x)) R.c := by
  have hv := hg.integrable_indicator ho.measurableSet
  have hs := finite_on_count R.J R.c
  refine ⟨ho,hw,R.J.finite_toSet.countable,fun x hx => (R.atoms x hx).1,hv,
    fun x hx => indicator_of_notMem hx _,hs,?_⟩
  intro x hx
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let a := x-ε/2
  let b := x+ε/2
  have hi : Icc a b ⊆ U := by
    apply Subset.trans _ hb
    rw [Real.ball_eq_Ioo]
    exact Icc_subset_Ioo (by unfold a; linarith) (by unfold b; linarith)
  have ht : x ∈ Ioo a b := ⟨by unfold a; linarith,by unfold b; linarith⟩
  obtain ⟨Q,_,hq⟩ := probes a b
  let : SigmaFinite (Measure.count.restrict (↑R.J : Set ℝ)) :=
    counting_finite R.J.finite_toSet.countable
  have he : ∀ q ∈ Q, testsAs (U.indicator w) (U.indicator (fun x => R.g x))
      (Measure.count.restrict (↑R.J : Set ℝ)) R.c q := by
    intro q _
    rw [testsAs,masked_pair ho,masked_pair ho,finite_count_sum]
    exact R.weak (q.place (q.inside.trans hi))
  obtain ⟨c,hc⟩ := hq (hw.integrable_indicator ho.measurableSet) hv hs he x ht
  refine ⟨c,?_⟩
  filter_upwards [local_ae le_rfl ht hc,
    Eventually.filter_mono inf_le_left (ho.mem_nhds hx)] with t hu hh
  rwa [indicator_of_mem hh] at hu

#print axioms finite_on_count
#print axioms finite_count_sum
#print axioms masked_pair
#print axioms special_of_weak

end NonLocalLib.Kernel.Slicing
