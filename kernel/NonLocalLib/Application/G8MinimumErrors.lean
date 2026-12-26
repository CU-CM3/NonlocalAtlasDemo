module

public import NonLocalLib.Application.G8MinimumWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise jet estimate on and off the transition region
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

variable [Fintype ι] {M : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem masked_bound (B : Profile E) (h : LabelData μ Ω γ p a b s)
    (hr : 0 < r) (hr' : 2*r ≤ s) (hr₁ : r ≤ 1) (hm : Bounds B γ p Ω a b r M)
    {x : E} (hx : x ∈ Ω) (hc : 0 ≤ γ x)
    (he : ∀ i, dist x (p i) ≤ s → γ x = 1 + (b / dist x (p i))^a)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    jetError γ u G (B.mask r p * f) x ≤
      leftCost B a b * windows p a r γ u G x + 8*M * jetError (fun _ => 1) u G f x := by
  have hB : 0 ≤ leftCost B a b := by unfold leftCost; have := B.cost_pos (a := a) h.length; positivity
  have hM := hm.large
  have hm' := zero_le_one.trans hM
  obtain ⟨hw,hw'⟩ := window_bound (u := u) (G := G) p a hc hr
  have hO : 0 ≤ jetError (fun _ => 1) u G f x := by unfold jetError; positivity
  rw [jetError,Pi.mul_apply,fderiv_mul ((B.regular r p).differentiable (by simp) x)
    (hf.differentiable (by simp) x)]
  by_cases hi : ∃ i, dist x (p i) < r/2
  · obtain ⟨i,hi⟩ := hi
    have hz := B.zero_near h hr hr' i hi
    rw [Scale.flat_deriv hz,hz.self_of_nhds,zero_smul,smul_zero,add_zero,zero_mul,sub_zero,sub_zero]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hO)
    exact (zero_case B h.length hc hr).trans
      (mul_le_mul_of_nonneg_left (hw' i (hi.trans (half_lt_self hr))) hB)
  push Not at hi
  have hl := hm.regular x hx hi
  by_cases hm₀ : ∃ i, dist x (p i) < r
  · obtain ⟨i,hi'⟩ := hm₀
    have hd := B.weighted_slope h hr hr' hr₁ i hi' (he i (by linarith)) hc
    obtain ⟨ht,ht',_⟩ := B.outer_slope h hr hr' i hi'
    apply (compare_sq (u x) (f x) (G x) (fderiv ℝ f x) _ ht ht' hc
      (B.cost_pos h.length) hM hl hd (hd.trans hm.scale) (by positivity)).trans
    rw [jetError,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hw' i hi') hB) le_rfl
  push Not at hm₀
  have h₁ := B.clear hr hm₀
  rw [Scale.flat_deriv h₁,h₁.self_of_nhds,one_smul,smul_zero,add_zero,one_mul]
  apply le_add_of_nonneg_of_le (mul_nonneg hB hw)
  rw [jetError,one_mul,mul_add]
  have he' : 1 ≤ 8*M := by linarith
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) he')
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end NonLocalLib.Application.G8.Balls.Variational
