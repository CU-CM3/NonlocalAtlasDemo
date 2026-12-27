module

public import NonLocalLib.Application.G8InteriorLaplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Poisson equation and the Hölder bound on one and the same field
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

theorem traced_limit (h : Weak μ Ω u G F) (hr : 0 < R) (hi : ball z (3*R) ⊆ Ω)
    (ha : 0 < σ) (hq : Regular ψ (ball z (3*R)) σ)
    (hs : F =ᵐ[μ.restrict (ball z (3*R))] ψ)
    (hx : x ∈ ball z (R/2))
    {D : E →L[ℝ] E →L[ℝ] ℝ}
    (hd : Tendsto (fun i => second μ G (rad R i) x) atTop (𝓝 D))
    (b : OrthonormalBasis (Fin dim) ℝ E) :
    ∑ i, D (b i) (b i) = mass μ * ψ x := by
  have h₁ (j : Fin dim) : Tendsto (fun i => second μ G (rad R i) x (b j) (b j))
      atTop (𝓝 (D (b j) (b j))) :=
    ((show Continuous (fun J : E →L[ℝ] E →L[ℝ] ℝ => J (b j) (b j)) by fun_prop).tendsto D).comp hd
  have ht := tendsto_finsetSum Finset.univ (fun j _ => h₁ j)
  have hx' := room' hr le_rfl hx (mem_closedBall_self hr.le)
  have h₂ := (recover_at h.source hs isOpen_ball (hq.continuous ha) hx').comp (rad_lim_pos hr)
  exact tendsto_nhds_unique ht (h₂.congr' (Eventually.of_forall fun i =>
    (laplace h (rad_pos hr i) ((room (rad_le hr i) hx).trans hi) b).symm))

/-- A continuous representative of the gradient is automatically
differentiable, with its derivative satisfying the trace identity. -/
theorem poisson_regular (h : Weak μ Ω u G F) (hr : 0 < R) (hi : ball z (3*R) ⊆ Ω)
    (ha : 0 < σ) (ha' : σ < 1) (hq : Regular ψ (ball z (3*R)) σ)
    (hs : F =ᵐ[μ.restrict (ball z (3*R))] ψ)
    (hg : ContinuousOn (precise μ G) (ball z (3*R))) :
    Regular (fderiv ℝ (precise μ G)) (ball z (R/2)) σ ∧
      ∀ x ∈ ball z (R/2), DifferentiableAt ℝ (precise μ G) x ∧
        ∀ b : OrthonormalBasis (Fin dim) ℝ E,
          ∑ i, fderiv ℝ (precise μ G) x (b i) (b i) = ψ x := by
  let W := fun y => mass μ • precise μ G y
  have hm := mass_pos μ
  have hw (x) (hx : x ∈ ball z (R/2)) :
      Tendsto (fun i => avg μ G (rad R i) x) atTop (𝓝 (W x)) :=
    (recover_at h.grad (ae_restrict_of_ae (precise_ae h.grad)) isOpen_ball hg
      (room' hr le_rfl hx (mem_closedBall_self hr.le))).comp (rad_lim_pos hr)
  obtain ⟨ht,hh⟩ := hessian_limit h hr hi ha ha' hq hs
  have hd (i : ℕ) (x) (hx : x ∈ ball z (R/2)) :
      HasFDerivAt (avg μ G (rad R i)) ((second μ G ∘ rad R) i x) x :=
    (h.compare_grad (rad_pos hr i) ((room (rad_le hr i) hx).trans hi)).differentiableAt.hasFDerivAt
  let H := limit (second μ G ∘ rad R)
  have he (x) (hx : x ∈ ball z (R/2)) :
      HasFDerivAt (precise μ G) ((mass μ)⁻¹ • H x) x := by
    have h' := hasFDerivAt_of_tendstoUniformlyOn (f:=avg μ G ∘ rad R)
      isOpen_ball ht hd hw hx
    have h₁ := h'.const_smul (mass μ)⁻¹
    have h₂ : (mass μ)⁻¹ • W = precise μ G := by
      funext y
      exact inv_smul_smul₀ hm.ne' _
    rw [h₂] at h₁
    exact h₁
  refine ⟨(hh.scale (inv_pos.mpr hm)).congr (fun x hx => (he x hx).fderiv.symm),
    fun x hx => ⟨(he _ hx).differentiableAt,fun b => ?_⟩⟩
  have h₀ := traced_limit h hr hi ha hq hs hx (D:=H x) (ht.tendsto_at hx) b
  rw [(he _ hx).fderiv]
  change ∑ i, (mass μ)⁻¹ * H x (b i) (b i) = _
  rw [← Finset.mul_sum,h₀,inv_mul_cancel_left₀ hm.ne']

#print axioms poisson_regular

end NonLocalLib.Application.G8.Interior
