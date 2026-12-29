module
public import NonLocalLib.Kernel.WorkWithLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak time derivative and work estimate from extended nonnegative spatial limits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open scoped RealInnerProductSpace
open Set Filter Topology MeasureTheory
open scoped ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C L : ℝ} {b db u : ℝ → H} {p : ℕ → H → ℝ} {x w y q : ℕ → ℝ → H}
    {x₀ w₀ : H} {R : ℝ → ℝ} {G : ℝ → ℝ≥0∞}

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

theorem price_work {I : ℝ≥0∞} (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T))
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (h₀ : ∀ n, x n 0 = x₀) (hv : ∀ n, w n 0 = w₀)
    (hi : Tendsto (fun n => ENNReal.ofReal (p n x₀)) atTop (𝓝 I)) (hf : I ≠ ∞)
    (hu : ∀ t ∈ Icc 0 T, Tendsto (fun n => x n t) atTop (𝓝 (u t)))
    (hl : ∀ t ∈ Icc 0 T, G t ≤ liminf (fun n => ENNReal.ofReal (p n (x n t))) atTop) :
    (∀ t ∈ Icc 0 T, G t < ∞) ∧
    ∃ z : Path T H,
      (∀ ψ dψ : ℝ → H, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t, dψ t⟫)) ∧
      ∀ᵐ t ∂time T, (G t).toReal + ρ / 2 * ‖z t‖ ^ 2 - ⟪b t, u t⟫ ≤
        I.toReal + ρ / 2 * ‖w₀‖ ^ 2 - ⟪b 0, x₀⟫ - ∫ s in (0 : ℝ)..t, ⟪db s, u s⟫ := by
  have hpc : Tendsto (fun n => p n x₀) atTop (𝓝 I.toReal) := by
    refine ((ENNReal.tendsto_toReal hf).comp hi).congr' ?_
    filter_upwards with n
    have h := (hm n).nonneg 0 ⟨le_rfl,hT⟩
    rw [h₀] at h
    exact ENNReal.toReal_ofReal h
  have hc : ContinuousOn b (Icc 0 T) := fun t ht => (hb t ht).continuousWithinAt
  obtain ⟨B,_,he⟩ := initialWorkBound hρ hc hm h₀ hv
    (L := I.toReal) (fun _ h => hpc.eventually (gt_mem_nhds h))
  constructor
  · intro t ht
    refine (hl t ht).trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B)))
    refine (liminf_le_liminf ?_).trans_eq
      (tendsto_const_nhds (x := ENNReal.ofReal B) (f := (atTop : Filter ℕ))).liminf_eq
    exact Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal
      ((le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he n t ht))
  obtain ⟨z,φ,hφ,hw,hdt⟩ := derivative_limit hρ hT hm he h₀ hu
  refine ⟨z,hdt,?_⟩
  apply varying_initial (R := fun t => (G t).toReal) hρ hb hd (fun n => hm (φ n))
    (fun n => he (φ n)) (fun n => h₀ _) (fun n => hv _) (hpc.comp hφ.tendsto_atTop)
    (fun t ht => (hu t ht).comp hφ.tendsto_atTop) _ hw
  intro t ht c h
  exact hφ.tendsto_atTop.eventually
    (below_liminf (hl t ht) (fun n => (hm n).nonneg t ht) c h)

#print axioms price_work

end NonLocalLib.Kernel.Trajectory
