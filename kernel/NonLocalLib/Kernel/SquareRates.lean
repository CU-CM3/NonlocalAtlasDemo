module

public import NonLocalLib.Kernel.FiniteSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Bounded jump rates preserve L²

Both the incoming and outgoing terms are controlled on a finite
measure space. This applies to nonsymmetric rates as well.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Function
open scoped Topology ENNReal RealInnerProductSpace
namespace NonLocalLib.Kernel.Jump.Square
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

open NonLocalLib.Kernel.Semigroup

theorem preserved (a b : Rate X) (u : Lp ℝ 2 μ) :
    MemLp (⇑(generator a b μ (forget μ u))) 2 μ := by
  let v := forget μ u
  have hv := L1.integrable_coeFn v
  have h2 : MemLp (⇑v) 2 μ := (Lp.memLp u).ae_eq (forget_ae u).symm
  let D := ∫ x, a.cap * ‖v x‖ ∂μ
  have hb : MemLp (fun x => D + μ.real univ * (b.cap * ‖v x‖)) 2 μ :=
    (memLp_const D).add ((h2.norm.const_mul b.cap).const_mul (μ.real univ))
  refine hb.mono' (Lp.memLp _).aestronglyMeasurable ?_
  filter_upwards [act_ae a b v] with x hx
  change ‖act a b v x‖ ≤ _
  rw [hx,Interaction.net]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ y, a.cap * ‖v y‖ + b.cap * ‖v x‖ ∂μ := by
      apply integral_mono (row a b v x).norm ((hv.norm.const_mul _).add (integrable_const _))
      intro y
      apply (norm_sub_le _ _).trans
      simp only [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (a.bound x y) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (b.bound x y) (norm_nonneg _))
    _ = _ := by
      rw [integral_add (hv.norm.const_mul _) (integrable_const _),integral_const,smul_eq_mul]

theorem square_action (a b : Rate X) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, (∀ u, ∀ᵐ x ∂μ,
        B u x = ∫ y, transfer a b (⇑u) x y ∂μ) ∧
      ∀ u t, 0 ≤ t → forget μ (evolve B u t) =
        evolve (generator a b μ) (forget μ u) t := by
  obtain ⟨B,hB,he⟩ := lift (generator a b μ) (preserved a b)
  refine ⟨B,fun u => ?_,he⟩
  have h := forget_ae (B u)
  rw [hB] at h
  filter_upwards [h,act_ae a b (forget μ u),forget_ae u] with x hx hu hv
  rw [← hx]
  change act a b (forget μ u) x = _
  rw [hu,Interaction.net]
  apply integral_congr_ae
  filter_upwards [forget_ae u] with y hy
  rw [transfer,transfer,hv,hy]

#print axioms square_action

end NonLocalLib.Kernel.Jump.Square
