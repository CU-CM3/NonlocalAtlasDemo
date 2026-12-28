module

public import NonLocalLib.Kernel.RadialPairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # One shrinking scale for sampling errors in p-energy estimates -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {u : X → ℝ} {p : ℕ} {δ ε s : ℝ} {η : ℝ → ℝ}

def slack (δ ε : ℝ) := Real.sqrt (2*δ/ε)
def innerRadius (δ ε : ℝ) := ε/(1+slack δ ε)
def outerRadius (δ ε : ℝ) := ε*(1+slack δ ε)
def lower (η : ℝ → ℝ) (m : ℕ) (δ ε : ℝ) :=
  fraction η (slack δ ε) * ((innerRadius δ ε)/ε)^m
def upper (η : ℝ → ℝ) (m : ℕ) (δ ε : ℝ) :=
  ((outerRadius δ ε)/ε)^m / fraction η (slack δ ε)

theorem slack_pos (δ ε : ℝ) : 0 ≤ slack δ ε := Real.sqrt_nonneg _

theorem allowance (hδ : 0 ≤ δ) (he : 0 < ε) :
    ε * (slack δ ε)^2 / 2 = δ := by
  rw [slack,Real.sq_sqrt (by positivity)]
  field_simp

theorem Profile.sandwich (h : Profile η) (d : ℕ) (he : 0 < ε)
    (ht : MeasurePreserving T μ ν) (hu : MemLp u p ν)
    (hδ : 0 ≤ δ) (hd : ∀ᵐ x ∂μ, dist x (T x) ≤ δ)
    (hq : 0 < fraction η (slack δ ε)) :
    lower η (d+p) δ ε * energy η μ d p (innerRadius δ ε) (u ∘ T) ≤
      energy η ν d p ε u ∧
    energy η ν d p ε u ≤
      upper η (d+p) δ ε * energy η μ d p (outerRadius δ ε) (u ∘ T) := by
  have hs := slack_pos δ ε
  have hi : 0 < innerRadius δ ε := by unfold innerRadius; positivity
  have ho : 0 < outerRadius δ ε := by unfold outerRadius; positivity
  have comp := h.pair_compare he ht hu hs (by rwa [allowance hδ he])
  have eq (r : ℝ) (hp : 0 < r) :
      (r/ε)^(d+p) * energy η μ d p r (u ∘ T) =
      (∫ z, pair η r p (u ∘ T) z ∂μ.prod μ) / ε^(d+p) := by
    rw [energy,div_pow]
    field_simp
  constructor
  · rw [lower,mul_assoc,eq _ hi,← mul_div_assoc,energy]
    exact div_le_div_of_nonneg_right comp.1 (by positivity)
  · rw [upper,div_mul_eq_mul_div,eq _ ho,le_div_iff₀ hq,mul_comm,energy,← mul_div_assoc]
    exact div_le_div_of_nonneg_right comp.2 (by positivity)

theorem Profile.scales (h : Profile η) {δ ε : ℕ → ℝ} (m : ℕ)
    (he : ∀ n, 0 < ε n) (hz : Tendsto ε atTop (𝓝 0))
    (hd : Tendsto (fun n => δ n/ε n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, 0 < fraction η (slack (δ n) (ε n))) ∧
    Tendsto (fun n => innerRadius (δ n) (ε n)) atTop (𝓝 0) ∧
    Tendsto (fun n => outerRadius (δ n) (ε n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lower η m (δ n) (ε n)) atTop (𝓝 1) ∧
    Tendsto (fun n => upper η m (δ n) (ε n)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n => slack (δ n) (ε n)) atTop (𝓝 0) := by
    simpa [slack,mul_div_assoc] using (hd.const_mul 2).sqrt
  have ha : Tendsto (fun n => 1+slack (δ n) (ε n)) atTop (𝓝 1) := by
    simpa using hs.const_add 1
  have hq := h.fraction_limit (fun n => slack_pos (δ n) (ε n)) hs
  refine ⟨hq.eventually (lt_mem_nhds one_pos),?_,?_,?_,?_⟩
  · simpa [innerRadius,Pi.div_def] using hz.div ha one_ne_zero
  · simpa [outerRadius] using hz.mul ha
  · have ht : Tendsto (fun n => innerRadius (δ n) (ε n)/ε n) atTop (𝓝 1) := by
      apply Tendsto.congr' _ (show Tendsto (fun n => (1+slack (δ n) (ε n))⁻¹) atTop
        (𝓝 1) by simpa using ha.inv₀ one_ne_zero)
      filter_upwards with n
      have := he n
      have := slack_pos (δ n) (ε n)
      unfold innerRadius
      field_simp
    simpa [lower] using hq.mul (ht.pow m)
  · have ht : Tendsto (fun n => outerRadius (δ n) (ε n)/ε n) atTop (𝓝 1) := by
      refine ha.congr' ?_
      filter_upwards with n
      exact (mul_div_cancel_left₀ _ (he n).ne').symm
    simpa [upper,Pi.div_def] using (ht.pow m).div hq one_ne_zero

#print axioms Profile.sandwich
#print axioms Profile.scales
end NonLocalLib.Kernel.RadialGraph
