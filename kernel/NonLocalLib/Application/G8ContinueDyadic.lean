module

public import NonLocalLib.Application.G8ContinueWeighted
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the dyadic estimates to a trace via all concentric means
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
open Real NonLocalLib.Kernel.Campanato
variable [Nontrivial E] {Ω : Set E} {u v γ : E → ℝ} {G H : E → E →L[ℝ] ℝ}
  {s a L R : ℝ}


/-- This value depends only on the almost-everywhere class on any neighborhood. -/
def trace (μ : Measure E) (u : E → ℝ) (z : E) :=
  limUnder (𝓝[>] (0:ℝ)) fun r => mean μ z r u

def traceC (μ : Measure E) (a L : ℝ) :=
  scale μ L / (1 - ratio (order E a))

omit [BorelSpace E] [Nontrivial E] [μ.IsAddHaarMeasure]
    [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem decay (ha : (finrank ℝ E : ℝ) < a+2) : 0 < order E a :=
  half_pos (sub_pos.mpr ha)

omit [BorelSpace E] [Nontrivial E] in
theorem scale_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hL : 0 < L) :
    0 < scale μ L := by
  have := unit_pos μ
  unfold scale capacity
  positivity

omit [BorelSpace E] [Nontrivial E] in
theorem traceC_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (ha : (finrank ℝ E : ℝ) < a+2) (hL : 0 < L) :
    0 < traceC μ a L :=
  div_pos (scale_pos μ hL) (sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) (decay ha)))

omit [BorelSpace E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem dyadic_limit {A : ℝ → ℝ} {D β : ℝ} (hβ : 0 < β) (hD : 0 ≤ D) (hr : 0 < r)
    (h : ∀ q t, 0 < q → q ≤ t → t ≤ 4*q → t ≤ r → dist (A q) (A t) ≤ D*t^β) :
    ∃ w : ℝ, Tendsto A (𝓝[>] 0) (𝓝 w) ∧ dist (A r) w ≤ D*r^β / (1-ratio β) := by
  have hq : ratio β < 1 := rpow_lt_one (by norm_num) (by norm_num) hβ
  let B := fun n => A (radius r n)
  have step (n) : dist (B n) (B (n+1)) ≤ D * r^β * ratio β^n := by
    rw [mul_assoc, ← exponent hr, dist_comm]
    exact h _ _ (positive hr (n+1)) (by rw [half]; linarith [positive hr n])
      (by rw [half]; linarith [positive hr n]) (bounded hr n)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (ratio β) (D*r^β) hq step)
  have ht (n) : dist (A (radius r n)) w ≤ D * radius r n ^ β / (1-ratio β) := by
    rw [exponent hr,←mul_assoc]
    exact dist_le_of_le_geometric_of_tendsto (ratio β) (D*r^β) hq step hw n
  refine ⟨w,?_,by simpa [radius] using ht 0⟩
  have hlim : Tendsto (fun q : ℝ => (D + D/(1-ratio β)) * (4*q)^β)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun q : ℝ => 4*q) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero,id_eq] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul (4:ℝ)
    simpa only [zero_rpow hβ.ne',mul_zero] using
      (h0.rpow_const (p := β) (Or.inr hβ.le)).const_mul (D+D/(1-ratio β))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (half_pos hr) : Iio (r/2) ∈ 𝓝 (0:ℝ)) |> mem_nhdsWithin_of_mem_nhds]
    with q hpos hsmall
  obtain ⟨n,hn,hn'⟩ := nearby hr (mem_Ioi.mp hpos) (mem_Iio.mp hsmall).le
  apply (dist_triangle _ (A (radius r n)) w).trans
  apply (add_le_add (h q _ hpos (by linarith [positive hr n]) hn' (bounded hr n))
    (ht n)).trans
  rw [show D * radius r n ^ β + D * radius r n ^ β / (1-ratio β) =
    (D+D/(1-ratio β)) * radius r n ^ β by ring]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (positive hr n).le hn' hβ.le)
    (add_nonneg hD (div_nonneg hD (sub_nonneg.mpr hq.le)))

theorem to_trace (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (ha : (finrank ℝ E : ℝ) < a+2) (hr : 0 < r) (hR : r ≤ R) :
    Tendsto (fun s => mean μ z s u) (𝓝[>] 0) (𝓝 (trace μ u z)) ∧
    dist (mean μ z r u) (trace μ u z) ≤ traceC μ a L * √(energy μ Ω γ G) * r ^ order E a := by
  obtain ⟨w, hw, he⟩ := dyadic_limit (A := fun s => mean μ z s u)
    (decay ha) (mul_nonneg (scale_pos μ Z.majorant).le (sqrt_nonneg _)) hr
    (fun _ _ h₁ h₂ h₃ h₄ => jump_bound Z U h₁ h₂ h₃ (h₄.trans hR))
  unfold trace traceC
  rw [hw.limUnder_eq]
  exact ⟨hw,he.trans_eq (by ring)⟩

end NonLocalLib.Application.G8.Balls
