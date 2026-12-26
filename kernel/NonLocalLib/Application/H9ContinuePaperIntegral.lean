module

public import NonLocalLib.Application.H9ContinueKernels
import Mathlib.Tactic.Ring

/-!
# H9 · The normalization 1/(2πi) in the two paper formulas
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {Q : ℂ → E →L[ℂ] E}
  {k n m N : ℕ} {α τ δ R θ : ℝ} {W AW f : ℕ → E} {F G : ℂ → E}
  {v Av u Au : E} {U AU g D : ℕ → E} {a c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}
variable [NormedSpace ℝ E]

def paperIntegral (τ δ R θ : ℝ) (n : ℕ) (F : ℂ → E) :=
  ((1:ℂ)/(2*(Real.pi:ℂ)*I)) • contour δ R θ (integrand τ n F)

theorem branch_eq (h : ∀ z ∈ patch δ R θ, F z = G z) : branch δ R θ F = branch δ R θ G := by
  unfold branch
  congr 1
  · apply intervalIntegral.integral_congr
    intro φ hφ
    dsimp only
    rw [h _ (subset_convexHull ℝ _ (.inl (.inl (mem_image_of_mem _ hφ))))]
  · apply intervalIntegral.integral_congr
    intro r hr
    have hh : point r θ ∈ patch δ R θ :=
      subset_convexHull ℝ _ (.inl (.inr (mem_image_of_mem (fun t => point t θ) hr)))
    dsimp only
    rw [h _ hh]

theorem contour_eq (h : ∀ z ∈ sheet τ δ R θ, F z = G z) (n : ℕ) :
    contour δ R θ (integrand τ n F) = contour δ R θ (integrand τ n G) := by
  unfold contour
  congr 1
  · apply branch_eq
    intro z hz
    rw [integrand,integrand,h _ (.inr ⟨z,.inl hz,rfl⟩)]
  · apply branch_eq
    intro z hz
    rw [integrand,integrand,h _ (.inr ⟨z,.inr hz,rfl⟩)]

variable [IsScalarTower ℝ ℂ E]

theorem branch_scale (δ R θ : ℝ) (c : ℂ) (F : ℂ → E) :
    branch δ R θ (fun z => c • F z) = c • branch δ R θ F := by
  unfold branch
  simp only [smul_comm _ c,intervalIntegral.integral_smul,smul_add]

theorem paper_eq (h : ∀ z ∈ sheet τ δ R θ, (τ:ℂ) • response k τ α Q z (F z) = G z)
    (n : ℕ) : integralTerm k τ α δ R θ Q n F = paperIntegral τ δ R θ n G := by
  rw [paperIntegral,← contour_eq (F := fun z => (τ:ℂ) • response k τ α Q z (F z)) h]
  unfold integralTerm inverseContour
  have he : integrand τ n (fun z => (τ:ℂ) • response k τ α Q z (F z)) =
      fun z => (τ:ℂ) • integrand τ n (fun w => response k τ α Q w (F w)) z := by
    funext z
    rw [integrand,integrand,smul_comm]
  rw [he,contour,contour,branch_scale,branch_scale,← smul_sub,smul_smul]
  congr 1
  ring

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem Admissible.nonzero (h : Admissible k τ α δ R θ M Q) (z : ℂ) (hz : z ∈ sheet τ δ R θ) :
    symbol k τ z ≠ 0 := slitPlane_ne_zero (h.sector.symbol_slit h.thin h.order h.six z hz)

theorem Admissible.constant (h : Admissible k τ α δ R θ M Q) (n : ℕ) (a : ℕ → ℂ)
    (Y : E) : integralTerm k τ α δ R θ Q n (constantTransform k a Y) =
      paperIntegral τ δ R θ n (fun z => mu k a z • kernel α Q (symbol k τ z) Y) :=
  paper_eq (fun z hz => constant_eq (h.nonzero z hz) h.sector.step α Q a Y) n

theorem Admissible.velocity (h : Admissible k τ α δ R θ M Q) (n : ℕ) (c : ℕ → ℂ)
    (Y : E) : integralTerm k τ α δ R θ Q n (velocityTransform τ k c Y) =
    paperIntegral τ δ R θ n (fun z => symbol k τ z • kernel α Q (symbol k τ z)
      (((moment 1 z + correction k c z)*(τ:ℂ)^2) • Y)) :=
  paper_eq (fun z hz => velocity_eq (h.nonzero z hz) α Q c Y) n

theorem Admissible.modes (h : Admissible k τ α δ R θ M Q) (n m : ℕ)
    (b : ℕ → ℕ → ℂ) (D : ℕ → E) :
    integralTerm k τ α δ R θ Q n (fun z =>
      taylorTransform τ m D z + startTransform τ k m 1 b D z) =
    paperIntegral τ δ R θ n (fun z =>
      symbol k τ z • kernel α Q (symbol k τ z) (subModes k m τ b D z)) := by
  apply paper_eq
  intro z hz
  rw [response_eq (h.nonzero z hz),subModes_eq]

theorem Admissible.wave_modes (h : Admissible k τ α δ R θ M Q) (n m : ℕ)
    (b : ℕ → ℕ → ℂ) (D : ℕ → E) :
    integralTerm k τ α δ R θ Q n (fun z =>
      symbol k τ z • taylorTransform τ m D z + startTransform τ k m 0 b D z) =
    paperIntegral τ δ R θ n (fun z =>
      symbol k τ z • kernel α Q (symbol k τ z) (waveModes k m τ b D z)) := by
  apply paper_eq
  intro z hz
  rw [response_eq (h.nonzero z hz),waveModes_eq k m h.sector.step]

theorem Admissible.remainder (h : Admissible k τ α δ R θ M Q) (n : ℕ) (F : ℂ → E) :
    integralTerm k τ α δ R θ Q n F =
    paperIntegral τ δ R θ n (fun z =>
      symbol k τ z • kernel α Q (symbol k τ z) ((τ:ℂ) • F z)) :=
  paper_eq (fun z hz => response_eq (h.nonzero z hz) α Q (F z)) n

theorem Admissible.wave_remainder (h : Admissible k τ α δ R θ M Q) (n : ℕ) (F : ℂ → E) :
    integralTerm k τ α δ R θ Q n (fun z => symbol k τ z • F z) =
    paperIntegral τ δ R θ n (fun z =>
      (symbol k τ z)^2 • kernel α Q (symbol k τ z) ((τ:ℂ) • F z)) :=
  paper_eq (fun z hz => differentiated_eq (h.nonzero z hz) α Q (F z)) n

#print axioms paper_eq

end NonLocalLib.Application.H9Continue
