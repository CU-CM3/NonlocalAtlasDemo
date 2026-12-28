module

public import NonLocalLib.Application.G8VoidsRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the density and allowing a moving center near a label
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {μ : Measure E} {T : E → E} {u : E → ℝ}
    {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞} {M ζ : ℝ≥0∞} {x : E}

variable {ν : Measure E} {ρ : E → ℝ≥0∞} {C : ℝ≥0∞} {D : Set E}

omit [MetricSpace E] [BorelSpace E] in
theorem density_bound (h : μ = ν.withDensity ρ) (hl : ∀ᵐ y ∂ν.restrict D, C ≤ ρ y)
    {s : Set E} (hs : MeasurableSet s) (hD : s ⊆ D) :
    C • ν.restrict s ≤ μ.restrict s := by
  rw [Measure.le_iff]
  intro A ha
  rw [smul_apply,Measure.restrict_apply ha,Measure.restrict_apply ha,h,
    withDensity_apply _ (ha.inter hs),smul_eq_mul,← setLIntegral_const]
  exact lintegral_mono_ae
    (ae_restrict_of_ae_restrict_of_subset (inter_subset_right.trans hD) hl)

theorem shift_bound (h : μ = ν.withDensity ρ) (hl : ∀ᵐ y ∂ν.restrict D, C ≤ ρ y)
    (hc : C ≠ 0) (hc' : C ≠ ⊤) (hx : ball x (r/2) ⊆ D)
    {b : E} (hb : b ∈ ball x (r/4)) (F : E → ℝ≥0∞) (d : ℕ) :
    (∫⁻ y in ball b (r/4), F y ∂ν) / ENNReal.ofReal r ^ d ≤
      C⁻¹ * ((∫⁻ y in ball x (r/2), F y ∂μ) / ENNReal.ofReal r ^ d) := by
  have hs : ball b (r/4) ⊆ ball x (r/2) := by
    intro y hy
    simp only [mem_ball] at hb hy ⊢
    linarith only [dist_triangle y b x,hb,hy]
  have hi := lintegral_mono' (density_bound h hl measurableSet_ball hx)
    (f := F) (g := F) le_rfl
  rw [lintegral_smul_measure,smul_eq_mul] at hi
  have he : (∫⁻ y in ball b (r/4), F y ∂ν) ≤
      (∫⁻ y in ball x (r/2), F y ∂μ) / C := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hc'),mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (lintegral_mono_set hs) zero_le) hi
  apply (ENNReal.div_le_div_right he _).trans_eq
  simp only [ENNReal.div_eq_inv_mul]
  ac_rfl

theorem nearby (hr : 0 < r) (hn : 0 < n) (hη : ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ η t)
    (ht : MeasurePreserving T μ (empirical z n)) (hd : ∀ᵐ y ∂μ, dist (T y) y ≤ r/2)
    (hm : M ≠ ⊤) (hz : ζ ≠ 0) (he : graph z L n d η r w u ≤ M)
    (i : ι) (hw : w (L i) = ζ) (hu : u (L i) = g i)
    (h : μ = ν.withDensity ρ) (hl : ∀ᵐ y ∂ν.restrict D, C ≤ ρ y)
    (hc : C ≠ 0) (hc' : C ≠ ⊤) (hx : ball (L i) (r/2) ⊆ D) :
    (⨆ b ∈ ball (L i) (r/4), (∫⁻ y in ball b (r/4), mismatch u (g i) (T y) ∂ν) /
      ENNReal.ofReal r ^ d) ≤ C⁻¹ * (M * scaleRatio n r ζ) := by
  refine iSup₂_le fun b hb => le_trans (shift_bound h hl hc hc' hx hb _ _) ?_
  exact mul_le_mul_of_nonneg_left (fixed_label hr hn hη ht hd hm hz he i hw hu) zero_le

end NonLocalLib.Application.G8.Voids
