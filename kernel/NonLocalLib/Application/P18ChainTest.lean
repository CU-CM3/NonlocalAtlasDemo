module

public import NonLocalLib.Kernel.BondChain
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Stable difference quotients away from a crack

One removes the chains containing a discarded bond. This transfer uses no
setwise inclusion of all future damaged centers in a fixed crack neighborhood.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Chains
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
local notation "Z" => Lp ℝ 2 μ

-- claim: P18-t4-4@1
/-- Step for (4.47). Under a test that vanishes on the exceptional chains,
replace the short stable average by the untruncated long quotient. Neither
the truncated strain nor its translates must converge pointwise. -/
theorem longTest {m : ℕ} (x w : Y → ℕ → ℝ) (s : Y → ℝ)
    (A R q : Z)
    (ha : ∀ᵐ y ∂μ, A y = (∑ i ∈ Finset.range m, w y i) / m)
    (hr : ∀ᵐ y ∂μ, R y = (x y m - x y 0)/((m:ℝ)*s y))
    (good : ∀ᵐ y ∂μ, q y ≠ 0 → ∀ i < m, w y i = (x y (i+1) - x y i)/s y) :
    ⟪A,q⟫ = ⟪R,q⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hr,good] with y a r e
  by_cases h : q y = 0
  · rw [h, inner_zero_right, inner_zero_right]
  rw [a,r,NonLocalLib.Kernel.BondChain.clean _ _ (e h)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem loss {F A R E q d : H} {δ M : ℝ}
    (hp : 0 ≤ δ) (ha : ‖A‖ ≤ M)
    (near : |⟪F,q⟫ - ⟪A,q⟫| ≤ δ)
    (good : ⟪A,q-d⟫ = ⟪R,q-d⟫)
    (small : ‖d‖ ≤ δ) (test : ‖q-d‖ ≤ ‖q‖)
    (long : ‖R-E‖ ≤ δ) :
    |⟪F,q⟫ - ⟪E,q⟫| ≤ δ * (1 + ‖q‖ + M + ‖E‖) := by
  have u := (abs_real_inner_le_norm (R-E) (q-d)).trans
    (mul_le_mul long test (norm_nonneg _) hp)
  have v := (abs_real_inner_le_norm (A-E) d).trans
    (mul_le_mul_of_nonneg_right (norm_sub_le _ _ |>.trans (add_le_add ha le_rfl)) (norm_nonneg _))
  have mp : 0 ≤ M := le_trans (norm_nonneg _) ha
  have v' := v.trans (mul_le_mul_of_nonneg_left small (add_nonneg mp (norm_nonneg _)))
  simp only [inner_sub_left,inner_sub_right] at u v' good
  rw [abs_le] at near u v' ⊢
  constructor <;> linarith

-- claim: P18-t4-4@1
/-- Step for (4.47). For each error scale use a long difference across
many short bonds. Inputs are the translation error of the averaged test,
the small norm of its discarded part, equality on good chains and the
strong long-quotient estimate on the test region. -/
theorem identify {f : ℕ → H} {E q : H} {M : ℝ} (hm : 0 ≤ M)
    (chains : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ A R d : H,
      ‖A‖ ≤ M ∧ |⟪f n,q⟫ - ⟪A,q⟫| ≤ δ ∧ ⟪A,q-d⟫ = ⟪R,q-d⟫ ∧
      ‖d‖ ≤ δ ∧ ‖q-d‖ ≤ ‖q‖ ∧ ‖R-E‖ ≤ δ) :
    Tendsto (fun n => ⟪f n,q⟫) atTop (𝓝 ⟪E,q⟫) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let B := 1 + ‖q‖ + M + ‖E‖
  have hb : 0 < B := by unfold B; positivity
  have ep : 0 < ε/2/B := by positivity
  filter_upwards [chains _ ep] with n ⟨a,r,d,ha,u,g,s,t,l⟩
  rw [Real.dist_eq]
  have e : (ε/2/B)*B < ε := by rw [div_mul_cancel₀ _ hb.ne']; linarith
  exact (loss ep.le ha u g s t l).trans_lt e
#print axioms longTest
#print axioms loss
#print axioms identify
end NonLocalLib.Application.P18.Chains
