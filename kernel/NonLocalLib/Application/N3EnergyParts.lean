module

public import NonLocalLib.Application.N3EnergyBond
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Testing by interior functions

Tao, Tian and Du (2017), (24)–(25). Moving the first
difference onto the comparison function at a fixed positive
displacement gives exactly the paired row with the missing
left branch. The test vanishes on the right constraint layer.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {δ s : ℝ} {k z η : ℝ → ℝ}

theorem jump_formula (hd : 0 < δ) (hs : s ∈ Icc 0 δ)
    (hz : Square (restrictBody δ z)) (he : ZeroTest δ k η) :
    Integrable (fun x => η x * HalfRow.jump z x s) μ ∧
      bond δ (restrictBody δ z) η s = ∫ x in J, η x * HalfRow.jump z x s := by
  let F (a x : ℝ) := -(η x * increment (body δ) (restrictBody δ z) a x)
  have i (a : ℝ) : Integrable (F a) := (he.square.product (increment_square hz δ a)).neg
  have e (x : ℝ) :
      increment (body δ) (restrictBody δ z) s x * increment (body δ) η s x =
      F s x + F (-s) (x+s) := by
    by_cases hx : x ∈ body δ <;> by_cases hy : x+s ∈ body δ <;>
      simp only [F,increment,add_neg_cancel_right,hx,hy,false_and,and_false,and_self,
        ↓reduceIte] <;> ring
  have h : (fun x => F s x + F (-s) x) = (L).indicator (fun x => η x * HalfRow.jump z x s) := by
    funext x
    by_cases hx : x ∈ L
    · rw [indicator_of_mem hx]
      have hx' := left_subset hd hx
      have hr : x+s ∈ body δ := ⟨add_nonneg hx.1 hs.1,add_le_add hx.2.le hs.2⟩
      simp only [F,increment,hx',hr,and_self,↓reduceIte,
        restrict_val _ hx',restrict_val _ hr,← sub_eq_add_neg,HalfRow.jump]
      by_cases le : s ≤ x
      · have hl : x-s ∈ body δ := ⟨sub_nonneg.mpr le,(sub_le_self x hs.1).trans hx'.2⟩
        simp only [le,hl,and_self,↓reduceIte,restrict_val _ hl]
        ring
      · have hl : x-s ∉ body δ := fun h' => le (sub_nonneg.mp h'.1)
        simp only [le,hl,and_false,↓reduceIte]
        ring
    · rw [indicator_of_notMem hx]
      simp [F,he.zero _ hx]
  have m : μ = volume.restrict L := Measure.restrict_congr_set Ioo_ae_eq_Ico
  have j : Integrable (fun x => F s x+F (-s) x) := (i s).add (i (-s))
  rw [h] at j
  constructor
  · rw [m]
    exact (integrable_indicator_iff measurableSet_Ico).mp j
  · unfold bond
    simp_rw [e]
    rw [integral_add (i s) ((i (-s)).comp_add_right s),integral_add_right_eq_self (F (-s)) s,
      ← integral_add (i s) (i (-s)),h,integral_indicator measurableSet_Ico,m]

#print axioms jump_formula

end NonLocalLib.Application.N3.Mixed
