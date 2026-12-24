module

public import NonLocalLib.Application.M7WeakConvolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import NonLocalLib.Application.M7Minimum
public import NonLocalLib.Kernel.CellBox
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.M7.Phases

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.WeakMinimum

/-!
# M7 · The exterior maximum principle (Proposition 3.2)

A single test with the signed distance to the obstacle controls both
excesses. The Poincaré input is used only on fields vanishing in Ω.
-/

variable {X E : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Phases μ ν E)

def jump (k : X → X → ℝ) (u v : X → ℝ) (z : X × X) :=
  k z.1 z.2 * (u z.1 - u z.2) * (v z.1 - v z.2)

/-- Exterior problem (2.12)–(2.14), using unscaled double integrals.
In the regional case ν=μ and there is no extra equation. -/
structure Exterior : Prop where
  eqon : ∀ u, ∀ᵐ x ∂μ, L.ext u x = u x
  test : ∀ u (v : X → ℝ), MemLp v 2 ν → v =ᵐ[μ] 0 →
    Integrable (jump L.k (L.ext u) v) (ν.prod ν) ∧
    (∫ z, jump L.k (L.ext u) v z ∂ν.prod ν) = 0
  coercive : ∀ v : X → ℝ, MemLp v 2 ν → v =ᵐ[μ] 0 →
    (∫ z, jump L.k v v z ∂ν.prod ν) ≤ 0 → v =ᵐ[ν] 0

def excess (s : ℝ) := s - min 1 (max (-1) s)

theorem excess_eq (s : ℝ) : excess s = 0 ↔ s ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · intro h
    rw [show s = min 1 (max (-1) s) from sub_eq_zero.mp h]
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  · intro h
    rw [excess,max_eq_right h.1,min_eq_right h.2,sub_self]

theorem excess_pair (s t : ℝ) :
    (excess s - excess t)^2 ≤ (s-t) * (excess s - excess t) := by
  have mono : Monotone (fun x : ℝ => min 1 (max (-1) x)) := by
    intro x y h
    exact min_le_min le_rfl (max_le_max le_rfl h)
  have inc : Monotone excess := by
    intro x y h
    unfold excess
    rcases le_total y (-1) with hy|hy
    · rw [max_eq_left hy,max_eq_left (h.trans hy)]
      exact sub_le_sub h le_rfl
    rcases le_total 1 x with hx|hx
    · rw [min_eq_left (hx.trans (le_max_right _ _)),
        min_eq_left ((hx.trans h).trans (le_max_right _ _))]
      exact sub_le_sub h le_rfl
    have i : x - min 1 (max (-1) x) ≤ 0 :=
      sub_nonpos.mpr (le_min hx (le_max_right _ _))
    exact i.trans (sub_nonneg.mpr ((min_le_right _ _).trans (max_le hy le_rfl)))
  have c : 0 ≤ (min 1 (max (-1) s)-min 1 (max (-1) t)) * (excess s-excess t) := by
    rcases le_total s t with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mono h)) (sub_nonpos.mpr (inc h))
    · exact mul_nonneg (sub_nonneg.mpr (mono h)) (sub_nonneg.mpr (inc h))
  unfold excess at c ⊢
  linarith only [c]

theorem maximumPrinciple (x : L.Exterior) : L.Preserves := by
  intro u hu
  let U := L.ext u
  let f := fun y => excess (U y)
  have b : ∀ᵐ y ∂μ, u y ∈ Icc (-1 : ℝ) 1 := hu
  have z : f =ᵐ[μ] 0 := by
    filter_upwards [x.eqon u,b] with y hy hb
    exact (excess_eq _).mpr (by rw [show U y = _ from hy]; exact hb)
  have m : MemLp f 2 ν := by
    have me : Measurable f :=
      (Lp.stronglyMeasurable U).measurable.sub (measurable_const.min
        (measurable_const.max (Lp.stronglyMeasurable U).measurable))
    refine (Lp.memLp U).mono me.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro y
    have eq := (excess_eq 0).mpr (by constructor <;> norm_num)
    have c := excess_pair (U y) 0
    rw [eq,sub_zero,sub_zero] at c
    change ‖excess (U y)‖ ≤ ‖U y‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,← sq_le_sq]
    linarith only [c,sq_nonneg (U y-excess (U y))]
  have zero : f =ᵐ[ν] 0 := by
    apply x.coercive f m z
    obtain ⟨i,e⟩ := x.test u f m z
    refine (integral_mono_of_nonneg ?_ i ?_).trans_eq e
    · exact Eventually.of_forall fun a => by
        rw [jump,mul_assoc,← sq]
        exact mul_nonneg (L.rows.pos _ _) (sq_nonneg _)
    · exact Eventually.of_forall fun a => by
        rw [jump,jump,mul_assoc,mul_assoc,← sq]
        exact mul_le_mul_of_nonneg_left (excess_pair _ _) (L.rows.pos _ _)
  filter_upwards [zero] with y hy
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ((excess_eq _).mp hy)

#print axioms maximumPrinciple

end NonLocalLib.Application.M7.Phases
end
