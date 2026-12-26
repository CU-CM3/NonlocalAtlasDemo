module

public import NonLocalLib.Application.H9ContinueErrorSample
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Discrete transfer of a single separated source mode
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

def discretePulse (M : Submodule ℂ (E × E)) (k m : ℕ) (α θ τ t : ℝ) (f : ℂ → ℂ) :=
  finiteContour t t⁻¹ (cutoffRadius τ θ) θ (discreteMode M k m α τ f)

theorem Expansion.equal (h : Expansion n F u) (he : ∀ z ∈ disc, F z = G z) :
    Expansion n G u := by
  obtain ⟨L,hL,h⟩ := h
  exact ⟨L,hL,fun z hz => (he z hz).symm.trans (h z hz)⟩

theorem corrected_diff (k : ℕ) (u₀ : ℕ → ℂ) :
    DifferentiableOn ℂ (correctedConstant k u₀) {(1:ℂ)}ᶜ :=
  (differentiableOn_id.div ((differentiableOn_const _).sub differentiableOn_id)
    (fun _ hz => sub_ne_zero.mpr (Ne.symm hz))).fun_add (prefix_entire _ _ _)

theorem sub_diff (k j : ℕ) (b : ℕ → ℂ) :
    DifferentiableOn ℂ (subMoment k j b) {(1:ℂ)}ᶜ :=
  ((moment_differentiable j).div_const _).fun_add (prefix_entire _ _ _)

theorem wave_diff (k j : ℕ) (b : ℕ → ℂ) :
    DifferentiableOn ℂ (waveMoment k j b) {(1:ℂ)}ᶜ := by
  have h : Differentiable ℂ (bdf k) := by
    rw [show bdf k = symbol k 1 by funext z; simp [symbol]]
    exact symbol_diff _ _
  exact ((h.differentiableOn.mul (moment_differentiable j)).div_const _).fun_add
    (prefix_entire _ _ _)

variable [CompleteSpace E]

theorem Admissible.mode (g : Admissible k τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ M (inverseAt M))
    (hm : 1 ≤ m) (hf : DifferentiableOn ℂ f {(1:ℂ)}ᶜ) (h : Expansion n F u)
    (x : E) (he : ∀ z ∈ disc, F z = (τ:ℂ)^(m-1) • (f z • x)) :
    transfer (discreteResponse M k τ α) u n =
      discretePulse M k m α θ τ (n*τ) f x := by
  have hs : Samples f (coeff f) := ⟨hf,fun j =>
    vector_expansion (hf.mono (Set.subset_union_left.trans g.sector.no_pole)) j⟩
  rw [discretePulse,← hs.transfer g hm x n]
  have hp := discreteResponse.expansion g n
  refine (hp.action h).unique ?_
  have hu := ((hs.exp n).scale ((τ:ℂ)^(m-1))).apply_const x
  simp only [smul_eq_mul] at hu
  refine (hp.action hu).equal ?_
  intro z hz
  rw [he z hz,mul_smul]

theorem Admissible.constant_mode (g : Admissible k τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ
    M (inverseAt M)) (u₀ : ℕ → ℂ) (x : E) :
    transfer (discreteResponse M k τ α) (constantSample k u₀ x) n =
      discretePulse M k 1 α θ τ (n*τ) (correctedConstant k u₀) x :=
  g.mode le_rfl (corrected_diff k u₀) (constant_expansion k n u₀ x) x
    (fun _ _ => by simp [constantTransform,correctedConstant])

theorem Admissible.velocity_mode (g : Admissible k τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ
    M (inverseAt M)) (c : ℕ → ℂ) (x : E) :
    transfer (discreteResponse M k τ α) (velocitySample τ k c x) n =
      discretePulse M k 2 α θ τ (n*τ) (velocityMoment k c) x :=
  g.mode (f := velocityMoment k c) (by decide) ((moment_differentiable 1).fun_add (prefix_entire _ _ _))
    (velocity_expansion τ k n c x) x (fun _ _ => by simp [velocityTransform,velocityMoment])

#print axioms Admissible.mode

end NonLocalLib.Application.H9Continue
