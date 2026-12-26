module

public import NonLocalLib.Application.E6JetsApprox
public import NonLocalLib.Application.E6JetsEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A uniform global bound for all derivative errors
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

theorem dist_small {Y : Type*} [PseudoMetricSpace Y] {v : ℕ → Y} {w : Y}
    (h : Tendsto v atTop (𝓝 w)) : Tendsto (fun n => dist (v n) w) atTop (𝓝 0) := by
  have ht := h.dist (tendsto_const_nhds (x := w))
  rw [dist_self] at ht
  exact ht

omit [Nontrivial E] in
theorem global_bound (hd : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    ∃ R > (0:ℝ), ∃ (a : ℕ → SumTest E) (e : ℕ → ℝ),
      (∀ n, a n ∈ smoothSpace E) ∧ Tendsto e atTop (𝓝 0) ∧ (∀ n, 0 ≤ e n) ∧
      (∀ n z, z ∉ Metric.closedBall 0 R → jetSum E (a n) z - jet F z = 0) ∧
      (∀ n z, ‖jetSum E (a n) z - jet F z‖ ≤ e n) := by
  obtain ⟨R,hR,a,ha,hF,ht⟩ := approx hd hk
  let J := fun n => restrictSum E R (a n)
  let e := fun n => dist (J n) (visible R hd)
  have he : Tendsto e atTop (𝓝 0) := dist_small (Y := Chart (E × ℝ) R) (v := J) (w := visible R hd) ht
  have h₁ (n : ℕ) (z : E × ℝ) (hz : z ∉ Metric.closedBall 0 R) :
      jetSum E (a n) z - jet F z = 0 := by
    rw [(ha n).1 z hz,hF z hz,sub_zero]
  refine ⟨R,hR,a,e,fun n => (ha n).2,he,fun _ => dist_nonneg,h₁,?_⟩
  intro n z
  by_cases hz : z ∈ Metric.closedBall 0 R
  · have h : dist (J n ⟨z,hz⟩) (visible R hd ⟨z,hz⟩) ≤ dist (J n) (visible R hd) :=
      ContinuousMap.dist_apply_le_dist (⟨z,hz⟩ : Patch _ R)
    unfold J at h
    rw [dist_eq_norm,restriction] at h
    exact h
  rw [h₁ n z hz,norm_zero]
  exact dist_nonneg

def physical (σ : ℝ) (F : E × ℝ → ℝ) (d z : E × ℝ) :=
  Column.weight σ z.2 * fderiv ℝ F z d

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem physical_meas (hd : ContDiff ℝ 1 F) (d : E × ℝ) :
    Measurable (physical σ F d) :=
  ((measurable_snd.pow_const (1-σ)).sqrt).mul
    (((hd.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable)

#print axioms global_bound

end Jets

end NonLocalLib.Application.E6Continue
