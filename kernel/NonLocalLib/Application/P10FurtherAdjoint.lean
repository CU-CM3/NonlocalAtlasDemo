module

public import NonLocalLib.Application.P10ContinuePrescribed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duality for signed integral operators on Lᵖ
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
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]


variable [IsFiniteMeasure μ]

theorem Bound.dualPair {l : S → S → ℝ} (h : Bound μ k C) (hl : Bound μ l C) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hs : ∀ x y, k x y = l y x) (u : Lp ℝ p μ) (v : Lp ℝ q μ) :
    pair μ p q (h.op hp u) v = pair μ p q u (hl.op hq v) := by
  let g := fun x y => k x y * u y * v x
  have hmeas : StronglyMeasurable (Function.uncurry g) :=
    (h.measurable.stronglyMeasurable.mul
      ((Lp.stronglyMeasurable u).comp_measurable measurable_snd)).mul
      ((Lp.stronglyMeasurable v).comp_measurable measurable_fst)
  have hi : Integrable (Function.uncurry g) (μ.prod μ) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    refine ⟨?_,?_⟩
    · filter_upwards [(h.integral_lp hp u).1] with x hx using hx.mul_const (v x)
    · have he := h.envelope_lp hp (Lp.stronglyMeasurable u).norm (Lp.memLp u).norm
        (fun _ => norm_nonneg _)
      change Integrable (fun x => ∫ y, ‖k x y * u y * v x‖ ∂μ) μ
      simp_rw [norm_mul,integral_mul_const]
      exact he.2.1.integrable_mul (Lp.memLp v).norm
  rw [pair_eq,pair_eq]
  calc
    _ = ∫ x, ∫ y, g x y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.op_apply hp u] with x hx
      rw [hx]
      simp only [g,kernel,integral_mul_const]
    _ = ∫ y, ∫ x, g x y ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hl.op_apply hq v] with y hy
      rw [hy]
      unfold kernel
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold g
      rw [hs x y]
      ring

theorem Bound.adjoint (h : Bound μ k C) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hs : ∀ x y, k x y = k y x) (u : Lp ℝ p μ) (v : Lp ℝ q μ) :
    pair μ p q (h.op hp u) v = pair μ p q u (h.op hq v) := by
  exact h.dualPair h hp hq hs u v

omit [IsFiniteMeasure μ] in
theorem mul_adjoint {b : S → ℝ} {B : ℝ} (hm : StronglyMeasurable b) (hb : 0 ≤ B)
    (hs : ∀ᵐ x ∂μ, ‖b x‖ ≤ B) (u : Lp ℝ p μ) (v : Lp ℝ q μ) :
    pair μ p q ((times μ b hm hb hs).applyLp u) v =
      pair μ p q u ((times μ b hm hb hs).applyLp v) := by
  rw [pair_eq,pair_eq]
  apply integral_congr_ae
  filter_upwards [(times μ b hm hb hs).coe u,(times μ b hm hb hs).coe v] with x hx hy
  rw [hx,hy]
  change b x * u x * v x = u x * (b x * v x)
  ring

end NonLocalLib.Application.P10.Periodic
