module

public import NonLocalLib.Application.H7FifthPhysical
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Computing the normalization of the strong inverse using Gamma factors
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
namespace Interval
namespace Physical


theorem beta_exact (hp : 0 < p) (hq : 0 < q) :
    betaValue p q = Real.Gamma p * Real.Gamma q / Real.Gamma (p+q) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,Complex.ofReal_mul,← Complex.Gamma_ofReal,← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal,Complex.ofReal_add,← Complex.betaIntegral_eq_Gamma_mul_div _ _
      (by exact hp) (by exact hq),betaValue,← intervalIntegral.integral_ofReal,Complex.betaIntegral]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  change ((x^(p-1) * (1-x)^(q-1):ℝ):ℂ) = _
  rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2),Complex.ofReal_sub,Complex.ofReal_sub,
    Complex.ofReal_sub,Complex.ofReal_one]

theorem beta_one (hp : 0 < p) : betaValue 1 p = 1/p := by
  rw [beta_exact one_pos hp,Real.Gamma_one,one_mul,add_comm,Real.Gamma_add_one hp.ne']
  have h := Real.Gamma_pos_of_pos hp
  field_simp

theorem slope_normalization (hs : s ∈ Ioo (3/4:ℝ) 1) :
    slopeFactor s (Axis.coefficient s) = Real.Gamma (2*s-1) := by
  have hp : 0 < 2*s-1 := by linarith [hs.1]
  have hq := sub_pos.mpr hs.2
  have h₁ := Real.Gamma_pos_of_pos hq
  have h₂ := Real.Gamma_pos_of_pos (add_pos hq hq)
  rw [slopeFactor,integralFactor,Axis.coefficient,show 1-(2*s-1) = 1-s+(1-s) by ring,
    beta_exact hq hq,beta_exact (add_pos hq hq) hp,show 1-s+(1-s)+(2*s-1) = 1 by ring,
    Real.Gamma_one]
  field_simp

#print axioms slope_normalization

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
