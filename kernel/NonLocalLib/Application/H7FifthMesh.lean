module

public import NonLocalLib.Application.H7FifthBothForms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The actual partition of the unit interval into N cells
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
variable {Z : Coordinates H E} {P : Response a i V}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]


namespace UnitMesh

def cell (j : Fin N) : Cell ((N:ℝ)⁻¹) where
  lo := (j.val:ℝ) / N
  hi := ((j.val:ℝ)+1) / N
  first := by positivity
  last := by
    have hN : (0:ℝ) < N := by exact_mod_cast j.pos
    rw [div_le_iff₀ hN,one_mul]
    exact_mod_cast j.isLt
  width := by ring
  lt := by
    have hN : (0:ℝ) < N := by exact_mod_cast j.pos
    exact div_lt_div_of_pos_right (by linarith) hN

theorem locate (j : Fin N) (x : ℝ) :
    x ∈ (cell j).set ↔ (j.val:ℝ) < x*N ∧ x*N ≤ (j.val:ℝ)+1 := by
  have hN : (0:ℝ) < N := by exact_mod_cast j.pos
  exact and_congr (div_lt_iff₀ hN) (le_div_iff₀ hN)

theorem cover (hN : 0 < N) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    ∃ j : Fin N, x ∈ (cell j).set := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hs := Nat.ceil_pos.mpr (mul_pos hx.1 hp)
  have hh : ⌈x*N⌉₊ ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left hp.le hx.2)
  let j : Fin N := ⟨⌈x*N⌉₊-1,by omega⟩
  have he : j.val.succ = ⌈x*N⌉₊ := Nat.sub_add_cancel hs
  refine ⟨j,(locate _ _).mpr ⟨Nat.lt_ceil.mp (by omega),?_⟩⟩
  rw [← Nat.cast_succ,he]
  exact Nat.le_ceil _

theorem disjoint {x : ℝ} (j k : Fin N) (hj : x ∈ (cell j).set) (hk : x ∈ (cell k).set) :
    j = k := by
  have a : j.val < k.val + 1 := by
    exact_mod_cast ((locate _ _).mp hj).1.trans_le ((locate _ _).mp hk).2
  have b : k.val < j.val + 1 := by
    exact_mod_cast ((locate _ _).mp hk).1.trans_le ((locate _ _).mp hj).2
  exact Fin.ext (by omega)

def grid (hN : 0 < N) : Uniform (Fin N) ((N:ℝ)⁻¹) where
  size := ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast hN)⟩
  C := cell
  cover := (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => cover hN hx)
  unique := Eventually.of_forall (fun _ => disjoint)

theorem reverse (j : Fin N) :
    (cell j.rev).lo = 1 - (cell j).hi ∧ (cell j.rev).hi = 1 - (cell j).lo := by
  have hp : (0:ℝ) < N := by exact_mod_cast j.pos
  simp only [cell,Fin.val_rev,Nat.cast_sub (show j.val+1 ≤ N from j.isLt),Nat.cast_add,Nat.cast_one]
  constructor <;> field_simp
  ring

#print axioms grid

end UnitMesh

end NonLocalLib.Application.H7.Fifth
