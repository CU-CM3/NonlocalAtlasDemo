module

public import NonLocalLib.Kernel.Jump
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Part of a bounded L¹ operator on L²

On a finite measure space the injection is bounded. If a bounded
mass-space operator preserves square integrability, its part on L²
has closed graph and intertwines both flows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Function
open scoped Topology ENNReal RealInnerProductSpace
namespace NonLocalLib.Kernel.Jump.Square
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem in_one (u : Lp ℝ 2 μ) : MemLp (⇑u) 1 μ :=
  (Lp.memLp u).mono_exponent (by norm_num)

def forgetLin (μ : Measure X) [IsFiniteMeasure μ] : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ where
  toFun u := (in_one u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (in_one (u+v)).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [Lp.coeFn_add u v,(in_one u).coeFn_toLp,(in_one v).coeFn_toLp] with x h hu hv
    simp only [h,Pi.add_apply,hu,hv]
  map_smul' c u := by
    apply Lp.ext
    refine (in_one (c • u)).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [Lp.coeFn_smul c u,(in_one u).coeFn_toLp] with x h hu
    simp only [h,Pi.smul_apply,hu,RingHom.id_apply]

def forget (μ : Measure X) [IsFiniteMeasure μ] : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (forgetLin μ).mkContinuous ((μ univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal)).toReal)
    (by
      intro u
      have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p:=1) (q:=2)
        (by norm_num) (Lp.memLp u).aestronglyMeasurable
      have heq : ⇑(forgetLin μ u) =ᵐ[μ] ⇑u := (in_one u).coeFn_toLp
      rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae heq,mul_comm]
      rw [← ENNReal.toReal_mul]
      apply ENNReal.toReal_mono _ he
      apply ENNReal.mul_ne_top (Lp.memLp u).eLpNorm_lt_top.ne
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))

theorem forget_ae (u : Lp ℝ 2 μ) : ⇑(forget μ u) =ᵐ[μ] ⇑u := (in_one u).coeFn_toLp

theorem injective : Injective (forget μ) := by
  intro u v h
  apply Lp.ext
  exact (forget_ae u).symm.trans (h.symm ▸ forget_ae v)

#print axioms injective

open NonLocalLib.Kernel.Semigroup

theorem lift (A : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (h : ∀ u : Lp ℝ 2 μ, MemLp (⇑(A (forget μ u))) 2 μ) :
    ∃ B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, (∀ u, forget μ (B u) = A (forget μ u)) ∧
      ∀ u t, 0 ≤ t → forget μ (evolve B u t) = evolve A (forget μ u) t := by
  let b (u : Lp ℝ 2 μ) := (h u).toLp _
  have hb : ∀ u, forget μ (b u) = A (forget μ u) := fun u => by
    apply Lp.ext
    exact (forget_ae _).trans (h u).coeFn_toLp
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := b
      map_add' := by
        intro u v
        apply injective
        simp only [hb,map_add]
      map_smul' := by
        intro c u
        change b (c • u) = c • b u
        apply injective
        simp only [hb,map_smul] }
  have hc : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro u x y hu hy
    apply injective
    have he := ((forget μ).continuous.tendsto y).comp hy
    have ha := ((A.continuous.comp (forget μ).continuous).tendsto x).comp hu
    have hj : (forget μ) ∘ (L ∘ u) = (A ∘ (forget μ)) ∘ u :=
      funext fun n => hb (u n)
    rw [hj] at he
    exact (tendsto_nhds_unique he ha).trans (hb x).symm
  let B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := ⟨L,hc⟩
  exact ⟨B,hb,fun u _ ht => intertwine B A (forget μ) hb u ht⟩

#print axioms lift

end NonLocalLib.Kernel.Jump.Square
