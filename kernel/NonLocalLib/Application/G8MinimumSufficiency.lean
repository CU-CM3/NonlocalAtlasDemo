module

public import NonLocalLib.Application.G8MinimumRecovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery by smooth functions constant near the punctures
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

variable [Fintype ι] [μ.IsAddHaarMeasure] [Nontrivial E]

theorem trace_closure (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : LabelData μ Ω γ p a b s) (H : Weighted μ Ω γ u G)
    (hg : AEStronglyMeasurable γ (μ.restrict Ω))
    (hc : ContinuousOn γ (closure Ω \ range p)) (hs : smoothH μ Ω u G)
    (Z : ∀ i, Label μ Ω γ (p i) a L R) (hR : 0 < R)
    (ht : ∀ i, trace μ u (p i) = 0) : labelClosure μ Ω γ p u G := by
  obtain ⟨B⟩ := has_profile E
  intro ε hε
  have he := (window_limit ho Z hR H h.critical ht).const_mul (leftCost B a b)
  rw [mul_zero] at he
  have hz : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ 2*r ≤ s ∧ r ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos h.radius)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hr hr' hr₁
    exact ⟨hr,by linarith [mem_Iio.mp hr'],(mem_Iio.mp hr₁).le⟩
  obtain ⟨r,⟨hr,hr',hr₁⟩,hsmall⟩ := (hz.and (he.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨M,hM⟩ := have_bounds B a b hb hc hr
  have hm : 0 < 8*M := mul_pos (by norm_num) (zero_lt_one.trans_le hM.large)
  obtain ⟨f,hf,hf'⟩ := hs _ (div_pos (half_pos hε) hm)
  obtain ⟨hi,hs'⟩ := masked_integral B ho hb h H hg hr hr' hr₁ hM hf
  refine ⟨B.mask r p * f,(B.regular r p).mul hf,?_,hi,hs'.trans_lt ?_⟩
  · intro i
    filter_upwards [B.zero_near h hr hr' i (x := p i) (by rw [dist_self]; exact half_pos hr)]
      with x hx
    rw [Pi.mul_apply,hx,zero_mul]
  exact (add_lt_add hsmall ((lt_div_iff₀' hm).mp hf')).trans_eq (add_halves ε)

end NonLocalLib.Application.G8.Balls.Variational
