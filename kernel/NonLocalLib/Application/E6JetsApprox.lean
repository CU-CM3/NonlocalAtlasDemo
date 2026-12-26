module

public import NonLocalLib.Application.E6JetsTranslate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Tensor approximation for arbitrary compact C¹ tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

theorem approach {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Submodule ℝ Y) (y : Y)
    (h : ∀ ε > 0, ∃ z ∈ A.topologicalClosure, dist z y ≤ ε) :
    y ∈ A.topologicalClosure := by
  apply (show IsClosed (A.topologicalClosure : Set Y) from isClosed_closure).closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z,hz,ht⟩ := h _ (half_pos hε)
  exact ⟨z,hz,(dist_comm _ _).trans_lt (ht.trans_lt (half_lt_self hε))⟩

theorem sequence {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Submodule ℝ Y) {y : Y} (h : y ∈ A.topologicalClosure) :
    ∃ q : ℕ → Y, (∀ n, q n ∈ A) ∧ Tendsto q atTop (𝓝 y) :=
  mem_closure_iff_seq_limit.mp h

theorem integration {X Y : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {G : X → ℝ} {F : X → Y}
    (hc : Continuous F) (hk : HasCompactSupport G) (he : ∀ x, G x = 0 → F x = 0)
    (B : Submodule ℝ Y) (h : ∀ x, F x ∈ B) :
    (∫ z, F z ∂μ) ∈ B.topologicalClosure := by
  apply closed_integral hc _ B h
  exact IsCompact.of_isClosed_subset hk (isClosed_tsupport _) (closure_mono
    (fun x hx hz => hx (he x hz)))

theorem chart_closed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [ProperSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {G H : X → ℝ} (hd : ContDiff ℝ 1 G)
    (hk : HasCompactSupport G) (R : ℝ) (A : Submodule ℝ (Chart X R)) (hh : ContDiff ℝ 1 H)
    (hm : ∀ z, sectionAt R G hh z ∈ A) :
    (∫ z, sectionAt R G hh z ∂μ) ∈ A.topologicalClosure := by
  refine integration (μ := μ) (Y := Chart X R) (F := sectionAt R G hh)
    (section_cont R hd hh) hk ?_ A hm
  intro z hz
  apply ContinuousMap.ext
  intro x
  change G z • jet H (x.val-z) = 0
  rw [hz,zero_smul]

theorem chart_approach {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    (R : ℝ) (A : Submodule ℝ (Chart X R)) (f : Chart X R)
    (h : ∀ ε > 0, ∃ z ∈ A.topologicalClosure, dist z f ≤ ε) :
    f ∈ A.topologicalClosure := approach (Y := Chart X R) A f h

theorem dense_from_sections {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [ProperSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {G : X → ℝ} (hd : ContDiff ℝ 1 G)
    (hk : HasCompactSupport G) (R : ℝ) (A : Submodule ℝ (Chart X R))
    (h : ∀ r > (0:ℝ), r ≤ 1 →
      ∃ H : X → ℝ, ∃ hh : ContDiff ℝ 1 H, HasCompactSupport H ∧
        (∀ x, 0 ≤ H x) ∧ (∫ x, H x ∂μ) = 1 ∧ Function.support H ⊆ Metric.ball 0 r ∧
        ∀ z, sectionAt R G hh z ∈ A) :
    visible R hd ∈ A.topologicalClosure := by
  apply chart_approach R A
  intro ε hε
  obtain ⟨r,hr,hr',hu⟩ := uniform (μ := μ) (R := R) hd hk hε
  obtain ⟨H,hh,hc,hn,hi,hs,hm⟩ := h r hr hr'
  have hm' := chart_closed μ hd hk R A hh hm
  exact ⟨_,hm',hu H hh hc hn hi hs⟩

omit [Nontrivial E] in
theorem dense (hd : ContDiff ℝ 1 F) (hk : HasCompactSupport F)
    (hF : Function.support F ⊆ Metric.closedBall 0 R) :
    visible (R+1) hd ∈ ((bounded E (R+1) ⊓ smoothSpace E).map (restrictSum E (R+1))).topologicalClosure := by
  apply dense_from_sections ((volume:Measure E).prod (volume:Measure ℝ)) hd hk
  intro r hr hr'
  obtain ⟨a,hf,hn,hi,hs⟩ := product E hr
  exact ⟨tensor a,tensor_diff a,tensor_compact a,hn,hi,hs,shifted_mem hF a hf hs hr'⟩

omit [Nontrivial E] in
theorem approx (hd : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    ∃ R > (0:ℝ), ∃ a : ℕ → SumTest E,
      (∀ n, a n ∈ bounded E R ⊓ smoothSpace E) ∧ (∀ x, x ∉ Metric.closedBall 0 R → jet F x = 0) ∧
      Tendsto (fun n => restrictSum E R (a n)) atTop (𝓝 (visible R hd)) := by
  obtain ⟨M,hM⟩ := (compact hk).isCompact.isBounded.subset_closedBall (0:E × ℝ)
  let R := max M 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hh : Function.support (jet F) ⊆ Metric.closedBall 0 R :=
    (subset_tsupport _).trans (hM.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  have hF : Function.support F ⊆ Metric.closedBall 0 R := fun x hx =>
    hh (fun h => hx (congrArg Prod.fst h))
  obtain ⟨q,hq,ht⟩ := sequence (Y := Chart (E × ℝ) (R+1)) _ (dense hd hk hF)
  choose a ha he using hq
  refine ⟨R+1,by positivity,a,ha,?_,ht.congr' (Eventually.of_forall fun n => (he n).symm)⟩
  exact fun x hx => not_not.mp fun h =>
    hx (Metric.closedBall_subset_closedBall (lt_add_one R).le (hh h))

#print axioms approx

end Jets

end NonLocalLib.Application.E6Continue
