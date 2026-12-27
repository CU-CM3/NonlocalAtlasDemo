module

public import NonLocalLib.Application.G8InteriorBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder convergence of the smoothed gradients for a locally bounded source
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [InnerProductSpace ℝ E] in
theorem room (hr : r ≤ R) (hx : x ∈ ball z (R/2)) :
    closedBall x (2*r) ⊆ ball z (3*R) := by
  intro y hy
  rw [mem_closedBall] at hy
  rw [mem_ball] at hx ⊢
  linarith [dist_triangle y x z,dist_nonneg (x:=x) (y:=z)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [InnerProductSpace ℝ E] in
theorem room' (ht : 0 < r) (hr : r ≤ R) (hx : x ∈ ball z (R/2)) :
    closedBall x r ⊆ ball z (3*R) :=
  (closedBall_subset_closedBall (show r ≤ 2*r by linarith)).trans (room hr hx)

theorem grad_limit (h : Weak μ Ω u G F)
    (hr : 0 < R) (hr' : R ≤ 1) (hi : ball z (3*R) ⊆ Ω)
    (ha : 0 < σ) (ha' : σ < 1)
    (hk : 0 < K) (hs : ∀ᵐ y ∂μ.restrict (ball z (3*R)), ‖F y‖ ≤ K) :
    TendstoUniformlyOn (avg μ G ∘ rad R) (limit (avg μ G ∘ rad R)) atTop (ball z (R/2)) ∧
      Regular (limit (avg μ G ∘ rad R)) (ball z (R/2)) σ := by
  apply dyadic (kappa:=fun t => t) field_kernel h.source hr ha ha' hk
  · apply initial weight_kernel.diff h.value hr (a:=-R⁻¹) isOpen_ball
    exact fun y hy => h.grad_eq hr ((room' hr le_rfl hy).trans hi)
  · exact fun r ht hr y hy => h.increment ht ((room' ht hr hy).trans hi)
  intro r ht hR y hy
  have h₁ : r ≤ r^σ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge ht (hR.trans hr') ha'.le
  refine ⟨0,K,?_,Or.inl rfl,?_⟩
  · rw [Real.norm_of_nonneg ht.le,mul_comm]
    exact mul_le_mul_of_nonneg_left h₁ hk.le
  have hb := ball_subset_closedBall.trans (room' ht hR hy)
  simpa only [sub_zero] using hs.filter_mono (ae_mono (Measure.restrict_mono hb le_rfl))

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Weak.second_increment (h : Weak μ Ω u G F) (hr : 0 < r)
    (hi : closedBall x (2*r) ⊆ Ω) :
    fderiv ℝ (avg μ G (r/2)) x - fderiv ℝ (avg μ G r) x =
      (-1:ℝ) • wave μ (fderiv ℝ field) F r x := by
  have hi' := (closedBall_subset_closedBall (show 2*(r/2) ≤ 2*r by linarith)).trans hi
  have hh := (h.compare_grad (half_pos hr) hi').differentiableAt.hasFDerivAt.sub
    (h.compare_grad hr hi).differentiableAt.hasFDerivAt
  have eq : (avg μ G (r/2) - avg μ G r) =ᶠ[𝓝 x] r • wave μ field F r := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    refine h.increment hr fun z hz => hi ?_
    rw [mem_closedBall] at hz ⊢
    linarith [mem_ball.mp hy,dist_triangle z y x]
  refine (hh.congr_of_eventuallyEq eq.symm).unique ?_
  have hd := (field_kernel.derivative h.source r x).const_smul r
  rw [smul_smul,mul_neg,mul_inv_cancel₀ hr.ne'] at hd
  exact hd

end NonLocalLib.Application.G8.Interior
