module
public import NonLocalLib.Kernel.FrameError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-scale projection inequality
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}
variable {μ : Measure E} [IsFiniteMeasure μ] {A : E → F} {x : E}

theorem two_errors (d a b : ℝ) :
    d^2 ≤ 2 * (d * (d+a-b)) + 2 * (a^2+b^2) := by
  nlinarith [sq_nonneg (d+a-b),sq_nonneg (a+b)]

theorem projected_compare {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x y u v z : F) :
    ⟪x-y,z⟫^2 ≤ 2 * ⟪x-y,⟪u,z⟫ • z - ⟪v,z⟫ • z⟫ +
      2 * (⟪u-x,z⟫^2 + ⟪v-y,z⟫^2) := by
  have h := two_errors ⟪x-y,z⟫ ⟪u-x,z⟫ ⟪v-y,z⟫
  simp only [inner_sub_left, inner_sub_right,real_inner_smul_right] at h ⊢
  linarith

theorem Frame.compare (h : Frame μ A) (hw : Measurable w) (hw' : Measurable G)
    (hb : ∀ᵐ y, ‖w y‖ ≤ M) (hb' : ∀ᵐ y, ‖G y‖ ≤ M)
    {s c : ℝ} (hr : 0 < r) (hs : 0 < s) (x : E)
    (hn : ‖w x‖ ≤ M) (hn' : ‖G x‖ ≤ M)
    (hc : ∀ y, c * ‖y‖^2 ≤ ∫ ξ, ⟪y,A ξ⟫^2 ∂μ) :
    c * ‖w x - G x‖^2 ≤ 4*M * ‖average μ A r w x - average μ A s G x‖ +
      2 * (localError μ A r w x + localError μ A s G x) := by
  let y := w x - G x
  have hy : ‖y‖ ≤ M+M := (norm_sub_le _ _).trans (add_le_add hn hn')
  have h₁ := h.average_int hw hb x hr
  have h₂ := h.average_int hw' hb' x hs
  have h₃ := h.err_int hw hb x hr
  have h₄ := h.err_int hw' hb' x hs
  have hz := ((h₁.sub h₂).const_inner y (𝕜 := ℝ))
  have hj := (hz.const_mul 2).add ((h₃.add h₄).const_mul 2)
  refine (hc y).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hj
    (ae_of_all _ fun ξ => projected_compare (w x) (G x) _ _ (A ξ))).trans ?_)
  rw [integral_add' (hz.const_mul 2) ((h₃.add h₄).const_mul 2),
    integral_const_mul,integral_const_mul,integral_add' h₃ h₄,
    integral_inner (h₁.sub h₂),integral_sub' h₁ h₂]
  refine add_le_add ?_ le_rfl
  let z := average μ A r w x - average μ A s G x
  change 2 * ⟪y,z⟫ ≤ 4*M * ‖z‖
  exact (mul_le_mul_of_nonneg_left ((real_inner_le_norm y z).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring)

#print axioms two_errors
#print axioms projected_compare
#print axioms Frame.compare

end NonLocalLib.Kernel.Observation
