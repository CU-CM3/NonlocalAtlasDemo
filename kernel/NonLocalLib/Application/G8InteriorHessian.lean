module

public import NonLocalLib.Application.G8InteriorGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Hölder right-hand side gives a Hölder second derivative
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

def second (μ : Measure E) (G : E → E →L[ℝ] ℝ) (r : ℝ) := fderiv ℝ (avg μ G r)

theorem hessian_limit (h : Weak μ Ω u G F)
    (hr : 0 < R) (hi : ball z (3*R) ⊆ Ω)
    (ha : 0 < σ) (ha' : σ < 1) (hq : Regular ψ (ball z (3*R)) σ)
    (hs : F =ᵐ[μ.restrict (ball z (3*R))] ψ) :
    TendstoUniformlyOn (second μ G ∘ rad R) (limit (second μ G ∘ rad R)) atTop (ball z (R/2)) ∧
      Regular (limit (second μ G ∘ rad R)) (ball z (R/2)) σ := by
  obtain ⟨K,hK,hψ⟩ := hq
  apply dyadic (kappa:=fun _ => (-1:ℝ)) field_kernel.diff h.source hr ha ha' hK
  · apply initial weight_kernel.diff.diff h.value hr (a:=(-R⁻¹)*(-R⁻¹)) isOpen_ball
    intro x hx
    rw [second,(h.compare_grad hr ((room le_rfl hx).trans hi)).fderiv,smul_smul]
  · exact fun r ht hR y hy => h.second_increment ht ((room hR hy).trans hi)
  intro r ht hR x hx
  have hb := ball_subset_closedBall.trans (room' ht hR hx)
  refine ⟨ψ x,K * r^σ,by simp,Or.inr (field_kernel.cancels μ),?_⟩
  filter_upwards [hs.filter_mono (ae_mono (Measure.restrict_mono hb le_rfl)),
    ae_restrict_mem measurableSet_ball] with y hy hy'
  rw [hy]
  have hh := hψ x (hb (mem_ball_self ht)) y (hb hy')
  have hn := mem_ball.mp hy'
  rw [dist_eq_norm] at hn
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hn.le ha.le) hK.le)

theorem hessian_of_limit (h : Weak μ Ω u G F)
    (hr : 0 < R) (hi : ball z (3*R) ⊆ Ω)
    (ha : 0 < σ) (ha' : σ < 1) (hq : Regular ψ (ball z (3*R)) σ)
    (hs : F =ᵐ[μ.restrict (ball z (3*R))] ψ)
    {W : E → E →L[ℝ] ℝ}
    (hw : ∀ x ∈ ball z (R/2), Tendsto (fun i => avg μ G (rad R i) x) atTop (𝓝 (W x))) :
    (∀ x ∈ ball z (R/2), DifferentiableAt ℝ W x) ∧
      Regular (fderiv ℝ W) (ball z (R/2)) σ := by
  obtain ⟨hc,hh⟩ := hessian_limit h hr hi ha ha' hq hs
  have h₁ (i : ℕ) (x : E) (hx : x ∈ ball z (R/2)) :
      HasFDerivAt (avg μ G (rad R i)) ((second μ G ∘ rad R) i x) x :=
    (h.compare_grad (rad_pos hr i) ((room (rad_le hr i) hx).trans hi)).differentiableAt.hasFDerivAt
  have h₂ (x) (hx : x ∈ ball z (R/2)) := hasFDerivAt_of_tendstoUniformlyOn
    isOpen_ball hc (f:=avg μ G ∘ rad R) h₁ hw hx
  exact ⟨fun x hx => (h₂ _ hx).differentiableAt,hh.congr (fun x hx => (h₂ _ hx).fderiv.symm)⟩

#print axioms hessian_of_limit

end NonLocalLib.Application.G8.Interior
