module

public import NonLocalLib.Application.P10FurtherCompatibility
public import NonLocalLib.Application.P10FurtherPairFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generators for the adjoint test equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
open NonLocalLib.Kernel.LinearEvolution
namespace Coeff
variable {Ω : Set X} {B C : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (m.restrict Ω)] (D : Coeff (m.restrict Ω) Y C B)
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (P : Cell X Y) (hp : p ≠ ∞)

local notation "μ" => m.restrict Ω
local notation "U" => Lp C(Y,ℝ) p μ
local notation "V" => Lp ℝ p μ

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q] {T : ℝ}

local notation "M" => Lp ℝ p (Measure.prod μ ν)
local notation "Z" => Lp C(Y,ℝ) q μ

def adjointScale (e : ℝ) :=
  (D.fastMedium _ (P.phase_cont e).stronglyMeasurable).applyLp.comp
    (D.kernel_bound.op hp - D.loss.applyLp)

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem scale_adjoint (hq : q ≠ ∞) (hs : ∀ s t, D.K s t = D.K t s)
    (e : ℝ) (u : V) (v : Lp ℝ q μ) :
    pair μ p q (D.atScale P hp e u) v =
      pair μ p q u (D.adjointScale P hq e v) := by
  simp only [atScale,micro,adjointScale,ContinuousLinearMap.comp_apply,
    clm_sub_apply,map_sub]
  rw [D.kernel_bound.adjoint hp hq hs]
  have hl (x : V) (y : Lp ℝ q μ) :
      pair μ p q (D.loss.applyLp x) y = pair μ p q x (D.loss.applyLp y) := by
    unfold loss
    apply mul_adjoint
  have hm (x : V) (y : Lp ℝ q μ) :
      pair μ p q ((D.fastMedium _ (P.phase_cont e).stronglyMeasurable).applyLp x) y =
        pair μ p q x ((D.fastMedium _ (P.phase_cont e).stronglyMeasurable).applyLp y) := by
    unfold fastMedium
    apply mul_adjoint
  rw [hl,hm,hm]

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem adjoint_bound (e : ℝ) : ‖D.adjointScale P hp e‖ ≤ B*(C+C) := by
  let G := D.kernel_bound.op hp
  let L := D.loss.applyLp (p := p)
  let Q := (D.fastMedium _ (P.phase_cont e).stronglyMeasurable).applyLp (p := p)
  apply (Q.opNorm_comp_le (G-L)).trans
  exact mul_le_mul ((D.fastMedium _ (P.phase_cont e).stronglyMeasurable).boundLp p)
    ((norm_sub_le G L).trans (add_le_add (D.kernel_bound.op_norm hp) (D.loss.boundLp p)))
    (norm_nonneg _) D.pos

theorem adjoint_defect (hΩ : MeasurableSet Ω) (he : ∀ n, ε n ≠ 0)
    (hε : Tendsto ε atTop (𝓝 0)) (z : U) :
    Tendsto (fun n => D.adjointScale P hp (ε n) (reconstruct μ P (ε n) z) -
      reconstruct μ P (ε n) (D.adjointGenerator ν hp z)) atTop (𝓝 0) := by
  let Q := fun e => (D.fastMedium _ (P.phase_cont e).stronglyMeasurable).applyLp (p := p)
  let R := fun e => reconstruct (p := p) μ P e
  change Tendsto (fun n => Q (ε n)
    (D.kernel_bound.op hp (R (ε n) z) - D.loss.applyLp (R (ε n) z)) -
    R (ε n) (D.medium.applyLp (D.gain ν hp z - D.slowLoss.applyLp z))) atTop (𝓝 0)
  simp only [R,loss_comm,← medium_comm D P,Q,map_sub,sub_sub_sub_cancel_right]
  simp only [← map_sub]
  have ht := (D.gain_limit ν P hp hΩ he hε z).norm.const_mul B
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  exact (Q (ε n)).le_of_opNorm_le
    ((D.fastMedium _ (P.phase_cont _).stronglyMeasurable).boundLp p) _

end Coeff

end NonLocalLib.Application.P10.Periodic
