module

public import NonLocalLib.Application.G8MinimumTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All functions in the weighted closure vanish at the labels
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

variable [μ.IsAddHaarMeasure] [Nontrivial E]

theorem same_trace (Z : Label μ Ω γ z a L R) (ha : (finrank ℝ E : ℝ) < a+2)
    (H : Weighted μ Ω γ u G) {f : E → ℝ} (hf : ∀ᶠ x in 𝓝 z, f x = 0) :
    trace μ (fun x => u x - f x) z = trace μ u z := by
  apply Tendsto.limUnder_eq
  apply (to_trace Z H ha Z.positive le_rfl).1.congr'
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hf
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht
  unfold mean
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have he : f x = 0 := h (ball_subset_ball (mem_Iio.mp ht).le hx)
  simp [he]

theorem closure_trace (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (Z : Label μ Ω γ z a L R) (ha : (finrank ℝ E : ℝ) < a+2)
    (H : Weighted μ Ω γ u G) (h : labelClosure μ Ω γ p u G) (i : ι) (hi : p i = z) :
    trace μ u z = 0 := by
  by_contra he
  let C := boundC μ a L R
  have hC : 0 < C := boundC_pos μ ha Z.majorant Z.positive
  have ht := abs_pos.mpr he
  obtain ⟨f,hf,hz,hj,hs⟩ := h _ (pow_pos (div_pos ht hC) 2)
  obtain ⟨hv,hg⟩ := control_smooth (μ := μ) ho hb hf
  have hu := subtract_h H.toH1 (hf.of_le (by simp)) hv hg
  have hi' : IntegrableOn (fun x => γ x * ‖G x - fderiv ℝ f x‖^2) Ω μ := by
    apply (Integrable.sub hj (H.value.sub hv).integrable_sq).congr
    exact Eventually.of_forall fun x => by simp [jetError]
  have hw : Weighted μ Ω γ (fun x => u x - f x) (fun x => G x - fderiv ℝ f x) :=
    ⟨hu,H.nonneg,hi'⟩
  have hm := point_bound Z hw ha
  rw [same_trace Z ha H (hi ▸ hz i)] at hm
  have h₀ : 0 ≤ ∫ x in Ω, (u x - f x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  change |trace μ u z| ≤ C * _ at hm
  rw [normH,size,Real.sq_sqrt h₀,energy,← integral_add hu.value.integrable_sq hi'] at hm
  have hl := (div_le_iff₀' hC).mpr hm
  exact (Real.sqrt_lt' (div_pos ht hC)).mpr hs |>.not_ge hl

end NonLocalLib.Application.G8.Balls.Variational
