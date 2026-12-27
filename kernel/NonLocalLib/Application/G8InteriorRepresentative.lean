module

public import NonLocalLib.Application.G8InteriorLocalBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixing one representative by the limit of annular means
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]

def precise (μ : Measure E) (g : E → Y) (x : E) :=
  (mass μ)⁻¹ • limUnder (𝓝[>] (0:ℝ)) (fun r => avg μ g r x)

theorem precise_of_tendsto {c : Y}
    (h : Tendsto (fun r => avg μ g r x) (𝓝[>] 0) (𝓝 (mass μ • c))) :
    precise μ g x = c := by
  rw [precise,h.limUnder_eq,inv_smul_smul₀ (mass_pos μ).ne']

variable [CompleteSpace Y]

theorem precise_ae (hg : Integrable g μ) : g =ᵐ[μ] precise μ g := by
  filter_upwards [average_points hg] with x hx
  exact (precise_of_tendsto hx).symm

omit [Nontrivial E] in
theorem avg_error (hg : Integrable g μ) {c : Y} (hr : 0 < r)
    (h : ∀ᵐ y ∂μ.restrict (ball x r), ‖g y - c‖ ≤ C) :
    ‖avg μ g r x - mass μ • c‖ ≤ mass μ * C := by
  have h₀ : Integrable (fun y => weight (coord x r y)) μ :=
    weight_kernel.base_integrable μ x hr
  have he : avg μ g r x - mass μ • c =
      (r^dim)⁻¹ • ∫ y, (weight (coord x r y)) • (g y-c) ∂μ := by
    simp_rw [smul_sub]
    rw [integral_sub (scale_int hg x r) (h₀.smul_const c),
      integral_smul_const,weight_int hr,smul_sub,smul_smul,
      inv_mul_cancel_left₀ (by positivity : r^dim ≠ 0)]
    rfl
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (h₀.mul_const C) ?_) (by positivity :
      (0:ℝ) ≤ (r^dim)⁻¹)).trans_eq ?_
  · filter_upwards [ae_imp_of_ae_restrict h] with y hy
    by_cases hb : y ∈ ball x r
    · rw [norm_smul,Real.norm_of_nonneg (weight_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hy hb) (weight_nonneg _)
    simp [weight_kernel.out hr hb]
  rw [integral_mul_const,weight_int hr]
  field_simp

theorem recover_at (hg : Integrable g μ) {v : E → Y} (he : g =ᵐ[μ.restrict Ω] v)
    (ho : IsOpen Ω) (hv : ContinuousOn v Ω) (hx : x ∈ Ω) :
    Tendsto (fun r => avg μ g r x) (𝓝[>] 0) (𝓝 (mass μ • v x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm := mass_pos μ
  have ht : 0 < ε/(2*mass μ) := by positivity
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (hv.continuousAt (ho.mem_nhds hx))
    _ ht
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho _ hx
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hδ : ∀ᶠ t in 𝓝 0, t < δ).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds hr : ∀ᶠ t in 𝓝 0, t < r).filter_mono nhdsWithin_le_nhds] with t hp hd hl
  have hs := (ball_subset_ball (x:=x) hl.le).trans hb
  rw [dist_eq_norm]
  refine (avg_error hg (c:=v x) (C:=ε/(2*mass μ)) (show 0 < t from hp) ?_).trans_lt ?_
  · filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)),
      ae_restrict_mem measurableSet_ball] with y hy hy'
    rw [hy,← dist_eq_norm]
    exact (hh ((mem_ball.mp hy').trans hd)).le
  exact lt_of_eq_of_lt (by field_simp) (half_lt_self hε)

theorem precise_on (hg : Integrable g μ) {v : E → Y}
    (he : g =ᵐ[μ.restrict Ω] v) (ho : IsOpen Ω) (hv : ContinuousOn v Ω) :
    EqOn (precise μ g) v Ω := fun _ hx => precise_of_tendsto (recover_at hg he ho hv hx)

end NonLocalLib.Application.G8.Interior
