module

public import NonLocalLib.Kernel.SampleCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Comparison of transported degrees for a radial graph -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Set

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {η : ℝ → ℝ} {r δ ε : ℝ} {d : ℕ}

/-- Mean degree. In an empirical probability measure each edge is
counted with mass 1/n, including the diagonal. -/
def degree (η : ℝ → ℝ) (μ : Measure X) (d : ℕ) (r : ℝ) (x : X) :=
  (∫ y, η (dist x y/r) ∂μ) / r^d

theorem Profile.measurable_degree (h : Profile η) (d : ℕ) (r : ℝ) :
    Measurable (degree η μ d r) := by
  have hi : Measurable (fun z : X × X => η (dist z.1 z.2 / r)) :=
    h.decreasing.measurable.comp ((measurable_fst.dist measurable_snd).div_const r)
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.div_const _

theorem Profile.row (h : Profile η) {r : ℝ} (hr : 0 < r) (x : X) :
    Integrable (fun y => η (dist x y/r)) μ := by
  refine (integrable_const (η 0)).mono'
    (h.decreasing.measurable.comp ((measurable_const.dist measurable_id).div_const r)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (h.nonneg _)]
  exact h.decreasing (by positivity)

theorem Profile.degree_sandwich (h : Profile η) (d : ℕ) (he : 0 < ε)
    (ht : MeasurePreserving T μ ν) (hδ : 0 ≤ δ) (hd : ∀ᵐ x ∂μ, dist x (T x) ≤ δ)
    (hq : 0 < fraction η (slack δ ε)) {x : X} (hx : dist x (T x) ≤ δ) :
    lower η d δ ε * degree η μ d (innerRadius δ ε) x ≤ degree η ν d ε (T x) ∧
    degree η ν d ε (T x) ≤ upper η d δ ε * degree η μ d (outerRadius δ ε) x := by
  have hs := slack_pos δ ε
  have hi : 0 < innerRadius δ ε := by unfold innerRadius; positivity
  have ho : 0 < outerRadius δ ε := by unfold outerRadius; positivity
  have eq (r : ℝ) (hp : 0 < r) :
      (r/ε)^d * degree η μ d r x = (∫ y, η (dist x y/r) ∂μ) / ε^d := by
    rw [degree,div_pow]
    field_simp
  have hi' := h.row (μ := ν) he (T x)
  have H := (ht.integrable_comp hi'.aestronglyMeasurable).mpr hi'
  have heq : (∫ y, η (dist (T x) y/ε) ∂ν) =
      ∫ y, η (dist (T x) (T y)/ε) ∂μ := by
    rw [← ht.map_eq,integral_map ht.measurable.aemeasurable]
    rw [ht.map_eq]
    exact hi'.aestronglyMeasurable
  have pair : ∀ᵐ y ∂μ,
      fraction η (slack δ ε) * η (dist x y / innerRadius δ ε) ≤ η (dist (T x) (T y)/ε) ∧
      fraction η (slack δ ε) * η (dist (T x) (T y)/ε) ≤ η (dist x y / outerRadius δ ε) := by
    filter_upwards [hd] with y hy
    obtain ⟨a,b⟩ := Transport.geometry x y hx hy
    exact h.both hs he dist_nonneg dist_nonneg (by linarith only [a,allowance hδ he])
      (by linarith only [b,allowance hδ he])
  constructor
  · rw [lower,mul_assoc,eq _ hi,← mul_div_assoc,degree,heq,← integral_const_mul]
    exact div_le_div_of_nonneg_right
      (integral_mono_ae ((h.row hi x).const_mul _) H (pair.mono fun _ h => h.1)) (by positivity)
  · rw [upper,div_mul_eq_mul_div,eq _ ho,le_div_iff₀ hq,mul_comm,degree,← mul_div_assoc,heq,
      ← integral_const_mul]
    exact div_le_div_of_nonneg_right
      (integral_mono_ae (H.const_mul _) (h.row ho x) (pair.mono fun _ h => h.2)) (by positivity)

#print axioms Profile.measurable_degree
#print axioms Profile.degree_sandwich
end NonLocalLib.Kernel.RadialGraph
