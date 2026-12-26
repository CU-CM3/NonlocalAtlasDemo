module

public import NonLocalLib.Application.P10TimeConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duality for signed integral operators on Lᵖ
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {m : Measure X}
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

namespace TimeFilter
variable {Ω : Set X} {T : ℝ} {g : X → ℝ}

def tail (g : X → ℝ) (n : ℕ) := {x | (n:ℝ) < |g x|}.indicator g

theorem tail_meas (hg : Measurable g) (n : ℕ) : Measurable (tail g n) :=
  hg.indicator (measurableSet_lt measurable_const hg.norm)

theorem tail_int (hg : Measurable g) (hi : Integrable g m) (n : ℕ) :
    Integrable (tail g n) m :=
  hi.indicator (measurableSet_lt measurable_const hg.norm)

theorem tail_small (hg : Measurable g) (hi : Integrable g m) :
    Tendsto (fun n => ∫ x, |tail g n x| ∂m) atTop (𝓝 0) := by
  have hz : (0:ℝ) = ∫ _ : X, (0:ℝ) ∂m := by simp
  rw [hz]
  apply tendsto_integral_of_dominated_convergence (fun x => |g x|)
    (fun n => (tail_meas hg n).norm.aestronglyMeasurable) hi.abs
  · intro n
    filter_upwards with x
    change ‖|tail g n x|‖ ≤ |g x|
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    by_cases h : (n:ℝ) < |g x|
    · rw [tail,indicator_of_mem h]
    · rw [tail,indicator_of_notMem h,abs_zero]
      exact abs_nonneg _
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |g x|)]
    with n hn
  change (0:ℝ) = |tail g n x|
  rw [tail,indicator_of_notMem (show x ∉ {a | (n:ℝ) < |g a|} from not_lt.mpr hn),abs_zero]

theorem cutoff (hg : Measurable g) (hi : Integrable g m)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ b : X → ℝ, Measurable b ∧ Integrable b m ∧ (∃ M : ℝ, ∀ x, ‖b x‖ ≤ M) ∧
      (∫ x, |(g-b) x| ∂m) ≤ δ := by
  obtain ⟨n,hn⟩ := ((tail_small hg hi).eventually (gt_mem_nhds hd)).exists
  refine ⟨g - tail g n,hg.sub (tail_meas hg n),hi.sub (tail_int hg hi n),⟨n,?_⟩,?_⟩
  · intro x
    by_cases hx : (n:ℝ) < |g x|
    · rw [Pi.sub_apply,tail,indicator_of_mem hx,sub_self,norm_zero]
      positivity
    · rw [Pi.sub_apply,tail,indicator_of_notMem hx,sub_zero,Real.norm_eq_abs]
      exact not_lt.mp hx
  rw [sub_sub_cancel]
  exact hn.le

variable [IsFiniteMeasure μ]

theorem op_sub {l : S → S → ℝ} {B D : ℝ} (h : Bound μ k C) (hl : Bound μ l B)
    (hd : Bound μ (k-l) D) (hp : p ≠ ∞) (u : Lp ℝ p μ) :
    ‖h.op hp u - hl.op hp u‖ ≤ D * ‖u‖ := by
  have he : h.op hp u - hl.op hp u = hd.op hp u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (h.op hp u) (hl.op hp u),h.op_apply hp u,hl.op_apply hp u,
      hd.op_apply hp u,(h.integral_lp hp u).1,(hl.integral_lp hp u).1] with x hs hx hy hxy hi hj
    rw [hs,Pi.sub_apply,hx,hy,hxy]
    simp only [kernel,Pi.sub_apply,sub_mul,integral_sub hi hj]
  rw [he]
  exact (hd.op hp).le_of_opNorm_le (hd.op_norm hp) u

end TimeFilter
end NonLocalLib.Application.P10.Periodic
