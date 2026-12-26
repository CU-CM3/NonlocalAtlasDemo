module

public import NonLocalLib.Application.H9ContinuePatch
public import NonLocalLib.Application.H9ContinueLinearity
public import NonLocalLib.Application.H9ContinueGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · From a finite BDF recurrence to the contour integral

For subdiffusion the slit-plane resolvent property suffices. For
diffusion waves a separate resolvent condition must be checked on
the image of the two patches. We keep this distinction explicit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open NonLocalLib.Application.H9Generating

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {Q : ℂ → E →L[ℂ] E}
  {k n m N : ℕ} {α τ δ R θ : ℝ} {W AW f : ℕ → E} {F G : ℂ → E}

def graph (M : Submodule ℂ (E × E)) (x y : E) : Prop := (x,y) ∈ M

def response (k : ℕ) (τ α : ℝ) (Q : ℂ → E →L[ℂ] E) (z : ℂ) : E →L[ℂ] E :=
  Q (fractional k τ α z)

/-- The BDF order, a sufficiently small enlargement, and the
two-sided resolvent on the actual symbol image. -/
structure Admissible (k : ℕ) (τ α δ R θ : ℝ) (M : Submodule ℂ (E × E))
    (Q : ℂ → E →L[ℂ] E) : Prop where
  sector : Sector τ δ R θ
  order : 1 ≤ k
  six : k ≤ 6
  thin : Real.exp (-(2*τ*R*Real.cos θ)) ≤ 17/16
  inverse : ∀ z ∈ sheet τ δ R θ, Resolvent (graph M) (fractional k τ α z)
    (response k τ α Q z)

theorem power_slit {z : ℂ} (hz : z ∈ slitPlane) (ha : 0 < α) (ha' : α < 1) :
    z^(α:ℂ) ∈ slitPlane := by
  have hp : |(log z * (α:ℂ)).im| < Real.pi := by
    rw [mul_im,ofReal_im,mul_zero,zero_add,ofReal_re,log_im,abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_right (abs_arg_le_pi z) ha.le).trans_lt
      (mul_lt_of_lt_one_right Real.pi_pos ha')
  obtain ⟨hl,hu⟩ := abs_lt.mp hp
  rw [cpow_def_of_ne_zero (slitPlane_ne_zero hz),mem_slitPlane_iff_arg]
  exact ⟨by rw [← log_im,log_exp hl hu.le]; exact hu.ne,exp_ne_zero _⟩

theorem Sector.subdiffusion (g : Sector τ δ R θ) (ha : 0 < α) (ha' : α < 1)
    (hk : 1 ≤ k) (hk' : k ≤ 6) (ht : Real.exp (-(2*τ*R*Real.cos θ)) ≤ 17/16)
    (hQ : ∀ z ∈ slitPlane, Resolvent (graph M) z (Q z)) : Admissible k τ α δ R θ M Q :=
  ⟨g,hk,hk',ht,fun z hz => hQ _ (power_slit (g.symbol_slit ht hk hk' z hz) ha ha')⟩

variable [CompleteSpace E]

theorem Admissible.holomorphic (a : Admissible k τ α δ R θ M Q) :
    DifferentiableOn ℂ (response k τ α Q) (sheet τ δ R θ) :=
  resolvent_holomorphic ((symbol_diff k τ).differentiableOn.cpow_const
    (a.sector.symbol_slit a.thin a.order a.six)) a.inverse

theorem Admissible.expansion (a : Admissible k τ α δ R θ M Q)
    (hw : ∀ j ≤ n, graph M (W j) (AW j)) (hf : Expansion n F f)
    (he : ∀ j ≤ n, conv (weights k τ α) W j - AW j = f j) :
    Expansion n (fun z => response k τ α Q z (F z)) W := by
  have h : Resolves n (fractional k τ α) (response k τ α Q) W AW :=
    fun z hz j hj => (a.inverse z (.inl hz)).left _ _ (hw j hj)
  exact h.expansion (weights_expansion (symbol_disc a.order a.six a.sector.step) α n)
    (a.holomorphic.mono Set.subset_union_left) hf he

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The inverse contour includes the Jacobian τ from (41).
Q(s) = (s−A)⁻¹, so the operator used here is δτ K(δτ). -/
def integralTerm (k : ℕ) (τ α δ R θ : ℝ) (Q : ℂ → E →L[ℂ] E) (n : ℕ) (F : ℂ → E) :=
  inverseContour τ δ R θ n (fun z => response k τ α Q z (F z))

theorem Admissible.invert (a : Admissible k τ α δ R θ M Q)
    (hw : ∀ j ≤ n, graph M (W j) (AW j)) (hf : Expansion n F f)
    (he : ∀ j ≤ n, conv (weights k τ α) W j - AW j = f j)
    (hF : DifferentiableOn ℂ F (sheet τ δ R θ)) :
    W n = integralTerm k τ α δ R θ Q n F :=
  a.sector.coefficient (a.expansion hw hf he) (a.holomorphic.clm_apply hF)

theorem Admissible.add (a : Admissible k τ α δ R θ M Q)
    (hF : DifferentiableOn ℂ F (sheet τ δ R θ))
    (hG : DifferentiableOn ℂ G (sheet τ δ R θ)) (n : ℕ) :
    integralTerm k τ α δ R θ Q n (fun z => F z+G z) =
      integralTerm k τ α δ R θ Q n F + integralTerm k τ α δ R θ Q n G := by
  unfold integralTerm
  simp only [map_add]
  exact a.sector.add (a.holomorphic.clm_apply hF) (a.holomorphic.clm_apply hG) _

#print axioms Admissible.invert

end NonLocalLib.Application.H9Continue
