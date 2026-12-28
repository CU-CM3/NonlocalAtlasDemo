module

public import NonLocalLib.Application.H7FifthCorrelation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Coercivity and reverse derivative control from the one-sided pairing
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}
variable (A : Reading L M e) (A' : Reading M L e)


namespace Energy

def constant (s c : ℝ) := (2*cost (1-s))/(c*betaValue (1-s) (1-s))

theorem constant_pos (hs : s ∈ Ioo (1/2:ℝ) 1) (hc : 0 < c) : 0 < constant s c := by
  have h : 1-s ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  exact div_pos (mul_pos two_pos (cost_pos ⟨h.1,by linarith [hs.1]⟩))
    (mul_pos hc (beta_pos h h))

def Pairing (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (L : Direction i m) (M : Direction i m')
    (hs : s < 1) (c : ℝ) := ∀ u v, a u v = -c * ⟪L.frac hs u,M.frac hs v⟫

variable (hs : s ∈ Ioo (1/2:ℝ) 1) (hc : 0 < c)
  (P : L.S.Paired M.S) (sign : ∀ u, M.d u = -L.d u)
  (h : Pairing a L M hs.2 c)

include A hc P sign h in
theorem coerces (u : X) : ‖L.frac hs.2 u‖^2 ≤ constant s c * a u u := by
  have hp : 1-s ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hb := beta_pos hp hp
  have e := potential_energy A (show 1-s ∈ Ioo (0:ℝ) (1/2) from
    ⟨hp.1,by linarith [hs.1]⟩) (L.d u)
  rw [L.frac_eq]
  refine e.trans_eq ?_
  rw [h _ _,L.frac_eq,M.frac_eq,sign,← L.S.pairing P hp.1,L.S.compose hp.1 hp.1,
    inner_neg_right,real_inner_smul_left,constant,← two_mul]
  field_simp

include A' hc P sign h in
theorem reverse_bound (u : X) : ‖M.frac hs.2 u‖ ≤ (constant s c*c)*‖L.frac hs.2 u‖ := by
  have h' : Pairing a.flip M L hs.2 c := by
    intro v w
    rw [LinearMap.flip_apply,h _ _,real_inner_comm]
  have he := coerces A' hs hc P.symm (fun u => by rw [sign,neg_neg]) h' u
  have hf := constant_pos hs hc
  rcases (norm_nonneg (M.frac hs.2 u)).eq_or_lt with hz|hz
  · rw [← hz]
    positivity
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [← sq]
  refine he.trans ?_
  rw [LinearMap.flip_apply,h _ _,neg_mul,← mul_neg,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)) hc.le) hf.le

#print axioms coerces
#print axioms reverse_bound

end Energy

end NonLocalLib.Application.H7.Fifth
