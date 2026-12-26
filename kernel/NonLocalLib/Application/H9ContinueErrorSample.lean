module

public import NonLocalLib.Application.H9ContinueErrorTransfer
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Sampling a generating function at a grid point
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

structure Samples (f : ℂ → ℂ) (w : ℕ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f {(1:ℂ)}ᶜ
  exp : ∀ n, Expansion n f w

def discreteResponse (M : Submodule ℂ (E × E)) (k : ℕ) (τ α : ℝ) :=
  coeff (response k τ α (inverseAt M))

variable [CompleteSpace E]

theorem Stable.admissible (h : Stable k α cfl β θ) (hm : sectorial M) (hb : a < β)
    (hs : smallStep M α cfl a τ) (g : Sector τ δ R θ) :
    Admissible k τ α δ R θ M (inverseAt M) := by
  obtain ⟨ht,hh⟩ := h.test τ δ R g
  refine ⟨g,h.order,h.six,ht,fun z hz => ?_⟩
  have ht' := Real.rpow_pos_of_pos g.step α
  have hx := hh z hz
  rw [← mul_div_cancel₀ β ht'.ne'] at hx
  apply hasInverse.spec
  apply hx.resolvent g.step hm.slit
  intro hc w hw
  obtain ⟨A,hA,hg⟩ := hs hc
  exact hA.exterior ((le_div_iff₀' ht').mpr (hg.trans hb.le) |>.trans_lt hw)

theorem discreteResponse.expansion (g : Admissible k τ α δ R θ M (inverseAt M)) (n : ℕ) :
    Expansion n (response k τ α (inverseAt M)) (discreteResponse M k τ α) :=
  vector_expansion (g.holomorphic.mono Set.subset_union_left) n

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem scaled_coeff (g : Sector τ δ R θ) (hm : 1 ≤ m) (hf : Samples f w)
    (hP : DifferentiableOn ℂ P (sheet τ δ R θ)) (hp : Expansion n P B) :
    (τ:ℂ)^(m-1) • conv w B n = finiteContour ((n:ℝ)*τ) δ R θ
      (fun z => ((τ:ℂ)^m * f (diskPoint τ z)) • P (diskPoint τ z)) := by
  have he := coefficient_formula g (((hf.exp n).product hp).scale ((τ:ℂ)^m))
    (((hf.diff.mono g.no_pole).smul hP).const_smul ((τ:ℂ)^m))
  have ht : (τ:ℂ) ≠ 0 := ofReal_ne_zero.mpr g.step.ne'
  apply (smul_right_injective _ ht)
  dsimp only
  rw [smul_smul,← pow_succ',Nat.sub_add_cancel hm]
  simp only [mul_smul]
  exact he

theorem Samples.transfer (g : Admissible k τ α δ R θ M (inverseAt M))
    (hm : 1 ≤ m) (hf : Samples f w) (x : E) (n : ℕ) :
    H9Continue.transfer (discreteResponse M k τ α)
      (fun j => ((τ:ℂ)^(m-1) * w j) • x) n =
      finiteContour ((n:ℝ)*τ) δ R θ (discreteMode M k m α τ f) x := by
  rw [transfer_scalar,scaled_coeff g.sector hm hf g.holomorphic
    (discreteResponse.expansion g n)]
  rfl

#print axioms Stable.admissible
#print axioms Samples.transfer

end NonLocalLib.Application.H9Continue
