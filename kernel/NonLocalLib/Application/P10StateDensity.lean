module

public import NonLocalLib.Application.P10StateBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform control extends consistency from a dense family
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]


theorem dense_limit {I : Type*} {g : I → U} (hg : DenseRange g)
    (D : ℕ → U →L[ℝ] V) {c : ℝ} (hc : ∀ n, ‖D n‖ ≤ c)
    (h : ∀ i, Tendsto (fun n => D n (g i)) atTop (𝓝 0)) (u : U) :
    Tendsto (fun n => D n u) atTop (𝓝 0) := by
  have h₀ := (norm_nonneg _).trans (hc 0)
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨i,hi⟩ := hg.exists_dist_lt u (show 0 < (δ/2)/(c+1) by positivity)
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hi
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (h i) (δ/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have h₁ := hN n hn
  rw [dist_zero_right] at h₁ ⊢
  have h₂ := (D n).le_of_opNorm_le (hc n) (u - g i)
  rw [map_sub] at h₂
  linarith [norm_nonneg (u - g i), norm_sub_norm_le (D n u) (D n (g i))]

theorem Bridge.dense_test (R : Bridge U V Z) {I : Type*} {g : I → U} (hg : DenseRange g)
    (A : ℕ → V →L[ℝ] V) (B : U →L[ℝ] U) {c : ℝ} (hc : ∀ n, ‖A n‖ ≤ c)
    (h : ∀ i, Tendsto (fun n => A n (R.sample n (g i)) - R.sample n (B (g i)))
      atTop (𝓝 0)) (u : U) :
    Tendsto (fun n => A n (R.sample n u) - R.sample n (B u)) atTop (𝓝 0) := by
  let D := fun n => (A n).comp (R.sample n) - (R.sample n).comp B
  have hd (n) : ‖D n‖ ≤ c + ‖B‖ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · apply ((A n).opNorm_comp_le _).trans
      exact (mul_le_of_le_one_right (norm_nonneg _) (R.contract n)).trans (hc n)
    · apply ((R.sample n).opNorm_comp_le _).trans
      exact mul_le_of_le_one_left (norm_nonneg _) (R.contract n)
  exact dense_limit hg D hd h u

end NonLocalLib.Application.P10.Periodic.State
