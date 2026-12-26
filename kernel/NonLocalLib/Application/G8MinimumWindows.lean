module

public import NonLocalLib.Application.G8MinimumControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The union of finitely many shrinking transition regions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

variable [Fintype ι]

def windows (p : ι → E) (a r : ℝ) (γ u : E → ℝ) (G : E → E →L[ℝ] ℝ) (x : E) :=
  ∑ i, (ball (p i) r).indicator (loss a r γ u G) x

omit [FiniteDimensional ℝ E] in
theorem window_int (H : Weighted μ Ω γ u G) :
    IntegrableOn (windows p a r γ u G) Ω μ :=
  integrable_finsetSum _ fun _ _ => (loss_int H).indicator measurableSet_ball

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem window_bound (p : ι → E) (a : ℝ) {x : E} (h : 0 ≤ γ x) (hr : 0 < r) :
    0 ≤ windows p a r γ u G x ∧
    ∀ i, dist x (p i) < r → loss a r γ u G x ≤ windows p a r γ u G x := by
  have hn (i : ι) : 0 ≤ (ball (p i) r).indicator (loss a r γ u G) x := by
    by_cases hx : x ∈ ball (p i) r
    · rw [indicator_of_mem hx]
      unfold loss
      positivity
    rw [indicator_of_notMem hx]
  refine ⟨Finset.sum_nonneg (fun i _ => hn i),fun i hi => ?_⟩
  have hm := Finset.single_le_sum (s := Finset.univ) (f := fun j =>
    (ball (p j) r).indicator (loss a r γ u G) x) (fun j _ => hn j) (Finset.mem_univ i)
  rwa [indicator_of_mem (mem_ball.mpr hi)] at hm

variable [μ.IsAddHaarMeasure] [Nontrivial E]

theorem window_limit (ho : IsOpen Ω) (Z : ∀ i, Label μ Ω γ (p i) a L R)
    (hR : 0 < R) (H : Weighted μ Ω γ u G) (ha : (finrank ℝ E : ℝ) < a+2)
    (ht : ∀ i, trace μ u (p i) = 0) :
    Tendsto (fun r => ∫ x in Ω, windows p a r γ u G x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he := tendsto_finsetSum Finset.univ fun i _ => costs_vanish ho (Z i) H ha (ht i)
  simp only [Finset.sum_const_zero] at he
  apply he.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr
  unfold windows
  rw [integral_finsetSum _ fun _ _ => (loss_int H).indicator measurableSet_ball]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_indicator measurableSet_ball,inter_eq_self_of_subset_right
    ((Z i).subset (mem_Iio.mp hr).le)]

end NonLocalLib.Application.G8.Balls.Variational
