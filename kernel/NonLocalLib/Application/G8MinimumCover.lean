module

public import NonLocalLib.Application.G8MinimumConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite covering estimate with a single interior reference ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

theorem cover (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Inward Ω) (hz : z ∈ Ω) (hr : 0 < r)
    (hs : ball z r ⊆ Ω) : control μ Ω (ball z r) Ω := by
  classical
  have h : ∀ i : closure Ω, ∃ s : ℝ, 0 < s ∧ control μ Ω (ball z r) (Ω ∩ ball i.val s) :=
    fun i => propagate ho hb hc hd hz hr hs _ i.property
  choose s hp H using h
  let B (i : closure Ω) := ball i.val (s i)
  have hu : closure Ω ⊆ ⋃ i, B i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hp _)⟩
  obtain ⟨J,hJ⟩ := hb.isCompact_closure.elim_finite_subcover B (fun _ => isOpen_ball) hu
  unfold control at H
  choose L hl hL using H
  refine ⟨∑ i ∈ J, L i,Finset.sum_nonneg (fun i _ => hl i),?_⟩
  intro f hf
  let A i := Ω ∩ B i
  let g i := (A i).indicator (fun x => f x ^ 2)
  have hm (i) : MeasurableSet (A i) := (ho.inter isOpen_ball).measurableSet
  have hi : IntegrableOn (fun x => f x^2) Ω μ := compact_integral hb (hf.continuous.pow 2)
  have hj (i) : Integrable (g i) μ :=
    (integrable_indicator_iff (hm i)).mpr (hi.mono_set inter_subset_left)
  have he : ∀ x, Ω.indicator (fun y => f y ^ 2) x ≤ ∑ i ∈ J, g i x := by
    intro x
    have hn (i) : 0 ≤ g i x := indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases hx : x ∈ Ω
    · obtain ⟨i,hi',hi''⟩ := mem_iUnion₂.mp (hJ (subset_closure hx))
      rw [indicator_of_mem hx,← show g i x = f x^2 from
        indicator_of_mem (show x ∈ A i from ⟨hx,hi''⟩) _]
      exact Finset.single_le_sum (f := fun i => g i x) (fun j _ => hn j) hi'
    rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg (fun i _ => hn i)
  rw [← integral_indicator ho.measurableSet,Finset.sum_mul]
  apply (integral_mono ((integrable_indicator_iff ho.measurableSet).mpr hi)
    (integrable_finsetSum _ (fun i _ => hj i)) he).trans
  rw [integral_finsetSum _ (fun i _ => hj i)]
  apply Finset.sum_le_sum
  intro i _
  unfold g
  rw [integral_indicator (hm i)]
  exact hL i f hf

end NonLocalLib.Application.G8.Balls.Variational
