module

public import NonLocalLib.Application.H7FifthDense
public import NonLocalLib.Application.H7FifthCoordinateRows

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Contractivity recovered from the consistent L1 estimates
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
variable (hs : s ∈ Ioo (0:ℝ) 1) (hr : 3/4 < s)



open UnitMesh

include hs hr
theorem contractive (ha : 0 < α) (ha' : α < 1) {v : Pivot} {x : ℝ → Pivot}
    (h : Solution (2*s) α t v x) (ht : 0 ≤ t) : ‖x t‖ ≤ ‖v‖ := by
  rcases ht.eq_or_lt with he|ht
  · rw [← he,h.trace]
  obtain ⟨C,hC,rate⟩ := domain_rates hs hr
  obtain ⟨_,_,_,O,J⟩ := physical_bounds hs hr
  have hlim : Tendsto (fun j => ‖v‖ + C*(refining t j/t + refining 1 j*t^(-α))*‖v‖)
      atTop (𝓝 ‖v‖) := by
    simpa using (((((refining_limit t).div_const t).add
      ((refining_limit 1).mul_const (t^(-α)))).const_mul C).mul_const ‖v‖).const_add ‖v‖
  apply ge_of_tendsto hlim
  filter_upwards with j
  let V := elements (grid (Nat.succ_pos j)) (direct hs)
  let Y := ↥(TrialSpace.image (interval.embed hs) V)
  let D : TrialSpace Y (interval.embed hs) V :=
    TrialSpace.canonical (embedding_injective O J) _
  let finite : FiniteDimensional ℝ Y :=
    finite_pivot (grid (Nat.succ_pos j)) (direct hs) (slope_injective O J)
  have hp := refining_pos ht j
  have hb := weight_pos ha ha' 0
  obtain ⟨U,hi,hu,_⟩ := D.solve (w := D.project v) J hp hb α (j+1)
  have hU := (D.weak_iff.mp hu).amplify (D.accretive J) ha ha' hp hb (j+1) le_rfl
  rw [amplification_l1 ha ha',one_pow,one_mul,hi] at hU
  have hh := (rate (Nat.succ_pos j) _ (2-2*s) α (j+1) ha ha' hp (Nat.succ_pos _) (by linarith)).2
    v _ x (D.physical_project U hi) ((rows_equivalent hp).mpr (D.physical_rows hu))
    (by rw [refining_equal]; exact h)
  rw [refining_equal,Function.comp_apply,D.same,show 2*s-1+(2-2*s) = 1 by ring,
    Real.rpow_one,Nat.cast_succ,← one_div] at hh
  apply (norm_le_norm_sub_add (x t) (D.embed (U (j+1)))).trans
  rw [add_comm,D.embed.norm_map]
  exact add_le_add (hU.trans (D.project_norm _)) hh

#print axioms contractive

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
