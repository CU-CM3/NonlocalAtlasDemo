module

public import NonLocalLib.Application.H9ContinueErrorPulse
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Extracting resolvent weights from finite contour coefficients

We do not assume convergence of any infinite solution series. The
analytic tail, the uniqueness of each coefficient and the inversion
all work with exactly n+1 coefficients.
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

def vectorTail (F : ℂ → E) : ℕ → ℂ → E
  | 0 => F
  | n+1 => dslope (vectorTail F n) 0

def coeff (F : ℂ → E) (n : ℕ) := vectorTail F n 0

theorem vector_split (F : ℂ → E) (j : ℕ) (z : ℂ) :
    vectorTail F j z = coeff F j + z • vectorTail F (j+1) z := by
  have he := sub_smul_dslope (vectorTail F j) 0 z
  rw [sub_zero] at he
  rw [coeff,show vectorTail F (j+1) = dslope (vectorTail F j) 0 from rfl,he]
  abel

theorem vector_derivative [CompleteSpace E] (h : DifferentiableOn ℂ F disc) (j : ℕ) :
    DifferentiableOn ℂ (vectorTail F j) disc := by
  induction j with
  | zero => exact h
  | succ j ih => exact ((ih.analyticOnNhd disc_open).dslope 0).differentiableOn

theorem vector_expansion [CompleteSpace E] (h : DifferentiableOn ℂ F disc) (n : ℕ) :
    Expansion n F (coeff F) := by
  refine ⟨vectorTail F (n+1),vector_derivative h _,?_⟩
  intro z _
  induction n with
  | zero =>
    simpa [prefixSum,vectorTail] using vector_split F 0 z
  | succ n ih =>
    rw [ih,vector_split F (n+1),prefixSum,prefixSum,sum_range_succ _ (n+1)]
    rw [smul_add,smul_smul,← pow_succ,← add_assoc]

def evaluation (x : E) : (E →L[ℂ] E) →ₗ[ℂ] E where
  toFun P := P x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Expansion.evaluate (h : Expansion n P B) (x : E) :
    Expansion n (fun z => P z x) (fun j => B j x) := by
  obtain ⟨L,hL,he⟩ := h
  refine ⟨fun z => L z x,hL.clm_apply (differentiableOn_const _),fun z hz => ?_⟩
  dsimp only
  rw [he _ hz]
  change evaluation x (prefixSum B n z + z^(n+1) • L z) = _
  simp only [prefixSum,map_add,map_sum,map_smul]
  rfl

theorem Expansion.map (h : Expansion n F u) (A : E →L[ℂ] E) :
    Expansion n (fun z => A (F z)) (fun j => A (u j)) := by
  obtain ⟨L,hL,he⟩ := h
  refine ⟨fun z => A (L z),(differentiableOn_const A).clm_apply hL,fun z hz => ?_⟩
  dsimp only
  rw [he _ hz]
  simp only [prefixSum,map_sum,map_add,map_smul]

variable [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem Expansion.unique (h : Expansion n F u) (g : Expansion n F v) : u n = v n := by
  obtain ⟨A,hA,h₁⟩ := h.primitive zero_lt_one
  obtain ⟨B,hB,h₂⟩ := g.primitive zero_lt_one
  have he (s : ℝ) : HasDerivAt (fun y => A (line 1 y)-B (line 1 y)) 0 s := by
    have hx : 0 < (line 1 s).re := by simp [line]
    have hd := ((hA _ hx).scomp s (line_deriv 1 s)).fun_sub ((hB _ hx).scomp s (line_deriv 1 s))
    rw [sub_self] at hd
    exact hd
  have hi := integral_endpoints (a := -Real.pi) (b := Real.pi)
    (fun s _ => (he s).hasDerivWithinAt) continuousOn_const
  rw [intervalIntegral.integral_zero] at hi
  have hc : ((2:ℂ)*Real.pi*I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have hq : ((2:ℂ)*Real.pi*I) • u n = ((2:ℂ)*Real.pi*I) • v n := by
    rw [← h₁ _ (one_mul _) 1,← h₂ _ (one_mul _) 1]
    have heq : A (line 1 Real.pi) - B (line 1 Real.pi) =
        A (line 1 (-Real.pi)) - B (line 1 (-Real.pi)) := sub_eq_zero.mp hi.symm
    rw [show A (line 1 Real.pi) = _ from sub_eq_iff_eq_add.mp heq]
    abel
  simpa only [inv_smul_smul₀ hc] using congrArg (fun x => ((2:ℂ)*Real.pi*I)⁻¹ • x) hq

theorem coefficient_formula (g : Sector τ δ R θ) (h : Expansion n F u)
    (hd : DifferentiableOn ℂ F (sheet τ δ R θ)) :
    u n = (τ:ℂ) • finiteContour ((n:ℝ)*τ) δ R θ (fun z => F (diskPoint τ z)) := by
  rw [g.coefficient h hd,inverseContour,finiteContour,smul_smul]
  simp only [ofReal_mul,ofReal_natCast,normalization,div_eq_mul_inv,one_mul]
  rfl

#print axioms Expansion.unique
#print axioms coefficient_formula

end NonLocalLib.Application.H9Continue
