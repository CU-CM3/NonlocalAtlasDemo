module

public import NonLocalLib.Application.G8ContinueEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The trace on a finite set of interior labels (G8, Theorem 2.2)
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


variable {ι : Type*} [Fintype ι] {p : ι → E} {b : ℝ}

theorem interior_labels (hΩ : IsOpen Ω) (hp : ∀ i, p i ∈ Ω) (hs : 0 < s) (hb : 0 < b)
    (ha : 0 ≤ a)
    (hg : ∀ᵐ x ∂μ.restrict Ω, ∀ i, dist x (p i) ≤ s/4 → (b / dist x (p i))^a ≤ γ x) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, Label μ Ω γ (p i) a ((b^a)⁻¹) R := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, ball (p i) r ⊆ Ω := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hΩ (p i) (hp i)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr
    exact (ball_subset_ball (mem_Iio.mp hr).le).trans hsub
  have hi : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hj : ∀ᶠ r in 𝓝[>] (0:ℝ), r < s/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < s/4 by positivity))
  obtain ⟨R,hR,h'R,hsR⟩ := (he.and (hi.and hj)).exists
  refine ⟨R,h'R,fun i => ⟨h'R,inv_pos.mpr (rpow_pos_of_pos hb _),hR i,?_⟩⟩
  intro r hr hrR
  have hz := (ball_subset_ball hrR).trans (hR i)
  have ht := ae_restrict_of_ae_restrict_of_subset hz hg
  have hn : ∀ᵐ x ∂μ, x ≠ p i := by
    rw [ae_iff]
    simp
  filter_upwards [ht,ae_restrict_mem measurableSet_ball,ae_restrict_of_ae
    hn] with x hx hball hne
  have hd := dist_pos.mpr hne
  have hm := mem_ball.mp hball
  have hl := (Real.rpow_le_rpow (by positivity : 0 ≤ b / r)
    (div_le_div_of_nonneg_left hb.le hd hm.le) ha).trans
      (hx i (hm.le.trans (hrR.trans hsR.le)))
  apply LE.le.trans _ (mul_le_mul_of_nonneg_left hl (by positivity :
    0 ≤ (b^a)⁻¹ * r^a))
  rw [Real.div_rpow hb.le hr.le]
  have := rpow_pos_of_pos hb a
  have := rpow_pos_of_pos hr a
  exact le_of_eq (by field_simp)

def labels (μ : Measure E) (p : ι → E) (u : E → ℝ) : ι → ℝ :=
  fun i => trace μ u (p i)

-- claim: G8-t2-2@1
/-- Theorem 2.2, including (34). Use the lower bound from (11) at
each label, with b = r₀ and s = R. The entire domain need not contain
the open balls of radius s/2. A smaller common radius gives the same
exponent by rescaling and changes only the uniform constant.
The finite product carries the maximum norm. -/
theorem trace_theorem (hΩ : IsOpen Ω) (hp : ∀ i, p i ∈ Ω) (hs : 0 < s) (hb : 0 < b)
    (ha : 0 ≤ a) (had : (finrank ℝ E : ℝ) < a+2)
    (hg : ∀ᵐ x ∂μ.restrict Ω, ∀ i, dist x (p i) ≤ s/4 → (b / dist x (p i))^a ≤ γ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ u G, Weighted μ Ω γ u G →
      (∀ i, Tendsto (fun r => mean μ (p i) r u) (𝓝[>] 0) (𝓝 (labels μ p u i))) ∧
      (∀ i, ContinuousAt u (p i) → labels μ p u i = u (p i)) ∧
      ‖labels μ p u‖ ≤ C * normH μ Ω γ u G ∧
      (∀ v H, Weighted μ Ω γ v H →
        (∀ c d : ℝ, labels μ p (fun x => c*u x + d*v x) =
          c • labels μ p u + d • labels μ p v) ∧
        (size μ Ω (u-v) ^ (2/(a+2)) ≤ s/2 →
          ‖labels μ p u - labels μ p v‖ ≤ C *
            (1 + (√(energy μ Ω γ G) + √(energy μ Ω γ H))) *
              size μ Ω (u-v) ^ (1 - (finrank ℝ E : ℝ)/(a+2)))) := by
  obtain ⟨R,hR,hZ⟩ := interior_labels hΩ hp hs hb ha hg
  let L := (b^a)⁻¹
  let C := max (boundC μ a L R) (boundC μ a L (R/s))
  have hC : 0 < C :=
    lt_of_lt_of_le (boundC_pos μ had (inv_pos.mpr (rpow_pos_of_pos hb a)) hR) (le_max_left _ _)
  refine ⟨C,hC,fun u G U => ⟨fun i => (to_trace (hZ i) U had hR le_rfl).1,
    fun i => at_point (hZ i) U had,?_,fun v H V => ⟨?_,?_⟩⟩⟩
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (sqrt_nonneg _))).2
    intro i
    rw [Real.norm_eq_abs]
    exact (point_bound (hZ i) U had).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sqrt_nonneg _))
  · intro c d
    funext i
    exact trace_linear (hZ i) U V had c d
  · intro h
    apply (pi_norm_le_iff_of_nonneg (by unfold size; positivity)).2
    intro i
    rw [Pi.sub_apply,←dist_eq_norm]
    apply (interpolation (hZ i) U V had hs h).trans
    apply mul_le_mul_of_nonneg_right _ (by unfold size; positivity)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

#print axioms trace_theorem

end NonLocalLib.Application.G8.Balls
