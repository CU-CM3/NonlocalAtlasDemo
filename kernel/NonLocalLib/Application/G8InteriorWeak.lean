module

public import NonLocalLib.Application.G8InteriorDivergence
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Commutation of weak first derivatives against compact tests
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

def directional (ψ : E → ℝ) (v : E) (x : E) := fderiv ℝ ψ x v

structure Test (Ω : Set E) (ψ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  inside : tsupport ψ ⊆ Ω

theorem Test.diff (h : Test Ω ψ) (v : E) : Test Ω (directional ψ v) := by
  have hs : tsupport (directional ψ v) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    exact tsupport_fderiv_subset ℝ (f:=ψ) (subset_closure (show fderiv ℝ ψ x ≠ 0 from
      fun he => hx (by simp [directional,he])))
  exact ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
    h.compact.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans h.inside⟩

theorem dir_deriv (h : ContDiff ℝ ∞ ψ) (x v w : E) :
    directional (directional ψ v) w x = fderiv ℝ (fderiv ℝ ψ) x w v := by
  have hd := (h.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  unfold directional
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

variable [MeasurableSpace E] {μ : Measure E}

/-- We only test on Ω. Global integrability permits zero extension
outside the prescribed region without imposing a boundary equation. -/
structure Weak (μ : Measure E) (Ω : Set E) (u : E → ℝ) (G : E → E →L[ℝ] ℝ)
    (F : E → ℝ) : Prop where
  value : Integrable u μ
  grad : Integrable G μ
  source : Integrable F μ
  byParts : ∀ ψ, Test Ω ψ → ∀ v : E,
    (∫ y, ψ y * G y v ∂μ) = -(∫ y, u y * directional ψ v y ∂μ)
  poisson : ∀ ψ, Test Ω ψ → ∀ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
    (∑ i, ∫ y, directional ψ (b i) y * G y (b i) ∂μ) = -(∫ y, F y * ψ y ∂μ)

theorem Weak.curl (h : Weak μ Ω u G F) (ht : Test Ω ψ) (v w : E) :
    (∫ y, directional ψ w y * G y v ∂μ) = ∫ y, directional ψ v y * G y w ∂μ := by
  rw [h.byParts _ (ht.diff w),h.byParts _ (ht.diff v)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [dir_deriv ht.smooth,dir_deriv ht.smooth,
    (ht.smooth.contDiffAt (x:=y)).isSymmSndFDerivAt (by simp) v w]

end NonLocalLib.Application.G8.Interior
