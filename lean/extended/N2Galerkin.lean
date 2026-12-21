import TauCeti.NumericalAnalysis.Galerkin.QuasiOptimality
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
N2-theorem-2-6@1 · 2014 年版第 1645–1646 页 · 未编译草稿

固定 σ。V 表示 Tσ，B 表示 aσ，ℓ 表示由 f 诱导的载荷。
给定方程 (2.7)、(2.8) 的解和假设 2.4(i) 的最佳逼近性质。
证明只用强制性和有界性，故无需再次假定对称性或子空间闭性。
此处没有构造解，也没有让 σ 和 h 同时变化。
-/

open Filter Metric Topology

namespace NonlocalExtended.N2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- 取 ι 为正网格尺度、l 为趋向零的滤子，即得固定模型的误差界与收敛。 -/
theorem fixedModel {ι : Type*} {l : Filter ι}
    (B : V →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (W : ι → Submodule ℝ V) (u : V) (uh : ∀ i, W i)
    {C₁ C₂ : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂)
    (hcoer : ∀ v, C₁ * ‖v‖ ^ 2 ≤ B v v)
    (hbound : ∀ v w, |B v w| ≤ C₂ * ‖v‖ * ‖w‖)
    (hu : B u = ℓ) (huh : ∀ i, ∀ w : W i, B (uh i) w = ℓ w)
    (hdense : Tendsto (fun i ↦ infDist u (W i : Set V)) l (𝓝 0)) :
    (∀ i, ‖(uh i : V) - u‖ ≤ C₂ / C₁ * infDist u (W i : Set V)) ∧
      Tendsto (fun i ↦ (uh i : V)) l (𝓝 u) := by
  have hnorm : ‖B‖ ≤ C₂ :=
    B.opNorm_le_bound₂ h₂.le fun v w ↦ by simpa only [Real.norm_eq_abs] using hbound v w
  have herror (i : ι) : ‖(uh i : V) - u‖ ≤ C₂ / C₁ * infDist u (W i : Set V) := by
    -- 同一个载荷在离散测试空间上抵消，得到 Galerkin 正交性。
    have horth := B.galerkin_orthogonality (W i) hu (huh i)
    rw [norm_sub_rev]
    exact (B.norm_sub_le_of_coercive (W i) h₁ hcoer (u := u) (uh := uh i) horth).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnorm h₁.le) infDist_nonneg)
  refine ⟨herror, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) herror
    (by simpa using hdense.const_mul (C₂ / C₁))

#print axioms fixedModel

end NonlocalExtended.N2
