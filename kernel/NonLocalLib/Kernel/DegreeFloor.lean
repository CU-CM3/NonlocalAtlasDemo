module

public import NonLocalLib.Kernel.RadialDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # From volume density at small scales to a uniform positive degree -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Set

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {η : ℝ → ℝ} {r δ ε : ℝ} {d : ℕ}

/-- A lower bound only at points of the sampling measure is required. -/
def SmallBalls (μ : Measure X) (d : ℕ) : Prop :=
  ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ᵐ x ∂μ, ∀ t : ℝ, 0 < t → t ≤ R →
    c * t^d ≤ μ.real (Metric.ball x t)

theorem Profile.degree_floor (h : Profile η) (hr : 0 < r)
    {t c : ℝ} {x : X}
    (V : c*(t*r)^d ≤ μ.real (Metric.ball x (t*r))) :
    c*t^d*η t ≤ degree η μ d r x := by
  let B := Metric.ball x (t*r)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hi := h.row (μ := μ) hr x
  have hm : (∫ y, B.indicator (fun _ => η t) y ∂μ) ≤
      ∫ y, η (dist x y/r) ∂μ := by
    apply integral_mono ((integrable_const _).indicator hB) hi
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact h.decreasing ((div_le_iff₀ hr).mpr (by
        rw [dist_comm]; exact (Metric.mem_ball.mp hy).le))
    rw [indicator_of_notMem hy]
    exact h.nonneg _
  rw [integral_indicator hB,setIntegral_const,smul_eq_mul] at hm
  rw [degree,le_div_iff₀ (by positivity)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right V (h.nonneg t)).trans hm)
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem SmallBalls.lower (V : SmallBalls μ d) (h : Profile η) :
    ∃ b R : ℝ, 0 < b ∧ 0 < R ∧ ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → r ≤ R →
      b ≤ degree η μ d r x := by
  obtain ⟨c,R,hc,hr,hv⟩ := V
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < η t :=
    (h.regular.mono Ioi_subset_Ici_self).tendsto.eventually (lt_mem_nhds h.origin)
  obtain ⟨t,ht,hy⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and hf).exists
  change 0 < t at ht
  refine ⟨c*t^d*η t,R/t,by positivity,by positivity,?_⟩
  filter_upwards [hv] with x hx r hb hR
  exact h.degree_floor hb (hx _ (mul_pos ht hb) (by
    rw [mul_comm]; exact (le_div_iff₀ ht).mp hR))

#print axioms Profile.degree_floor
#print axioms SmallBalls.lower
end NonLocalLib.Kernel.RadialGraph
