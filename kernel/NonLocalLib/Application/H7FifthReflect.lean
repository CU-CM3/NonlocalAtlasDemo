module

public import NonLocalLib.Application.H7FifthMoves

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Reflection as a measure-preserving isometry on the real segment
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


theorem reflection_preserves :
    MeasurePreserving (fun x : ℝ => 1-x) Slide.segment Slide.segment := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (measurableSet_Ioc (a := (0:ℝ)) (b := 1))
  have he : (fun x : ℝ => 1-x) ⁻¹' Ioc 0 1 = Ico 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    grind
  rw [he,Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  exact h

def reflected : Pivot →ₗᵢ[ℝ] Pivot :=
  Lp.compMeasurePreservingₗᵢ ℝ _ reflection_preserves

theorem reflected_value (u : Pivot) : ∀ᵐ x ∂Slide.segment, reflected u x = u (1-x) :=
  Lp.coeFn_compMeasurePreserving u reflection_preserves

theorem reflected_twice (u : Pivot) : reflected (reflected u) = u := by
  apply Lp.ext
  filter_upwards [reflected_value (reflected u),reflection_preserves.quasiMeasurePreserving.ae
    (reflected_value u)] with x hx he
  exact hx.trans (he.trans (by rw [sub_sub_cancel]))

def mirror : Pivot ≃ₗᵢ[ℝ] Pivot :=
  LinearIsometryEquiv.ofSurjective reflected fun u => ⟨reflected u,reflected_twice u⟩

theorem mirror_value (u : Pivot) : ∀ᵐ x ∂Slide.segment, mirror u x = u (1-x) :=
  reflected_value u

theorem mirror_move (t : ℝ) (u : Pivot) : mirror (move t u) = move (-t) (mirror u) := by
  have he := reflection_preserves.quasiMeasurePreserving.ae (move_value t u)
  have hs := (measurePreserving_sub_right (volume : Measure ℝ) (-t)).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict (mirror_value u))
  have hn (c : ℝ) : ∀ᵐ x ∂Slide.segment, x ≠ c := by
    rw [ae_iff]
    simp
  apply Lp.ext
  filter_upwards [mirror_value (move t u),he,move_value (-t) (mirror u),ae_restrict_of_ae hs,
    hn (-t),hn (1-t)] with x hx hy hz ha hl hr
  rw [hx,hy,hz]
  by_cases hm : x- -t ∈ Ioc (0:ℝ) 1
  · have hm' : 1-x-t ∈ Ioc (0:ℝ) 1 := by
      simp only [mem_Ioc] at hm ⊢
      grind
    rw [indicator_of_mem hm',indicator_of_mem hm,ha hm]
    congr 1
    ring
  · have hm' : 1-x-t ∉ Ioc (0:ℝ) 1 := by
      simp only [mem_Ioc] at hm ⊢
      grind
    rw [indicator_of_notMem hm',indicator_of_notMem hm]

#print axioms mirror_move

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
