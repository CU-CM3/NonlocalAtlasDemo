module

public import NonLocalLib.Application.N4MeshShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fubini reduction and bounds on large displacements
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


def weighted (s : ℝ) (μ : Measure E) (u : E → ℝ) (z : E) :=
  radial (exponent E (2*s)) z * shift μ u z

theorem formula (hu : Measurable u) (hh : MemLp u 2 μ) (s : ℝ) :
    (MemLp (inc u) 2 (pairs μ s) ↔ Integrable (weighted s μ u) μ) ∧
    (Integrable (weighted s μ u) μ →
       (∫ q, inc u q ^ 2 ∂pairs μ s) = ∫ z, weighted s μ u z ∂μ) := by
  obtain ⟨ha,he⟩ := translated hu s μ
  have hm : Measurable (sectionCost s u) := by unfold sectionCost radial;fun_prop
  have hb (z : E) : Integrable (fun x => sectionCost s u (z,x)) μ :=
    (shift_sq hh z).const_mul (radial (exponent E (2*s)) z)
  have hx (z : E) : (∫ x, sectionCost s u (z,x) ∂μ) = weighted s μ u z :=
    by simp only [sectionCost,weighted,shift,integral_const_mul]
  have h : Integrable (sectionCost s u) (μ.prod μ) ↔ Integrable (weighted s μ u) μ := by
    rw [integrable_prod_iff hm.aestronglyMeasurable,and_iff_right (Eventually.of_forall hb)]
    apply integrable_congr
    refine Eventually.of_forall fun z => ?_
    rw [← hx]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => Real.norm_of_nonneg
      (mul_nonneg (rad_nn _ _) (sq_nonneg _))
  refine ⟨ha.trans h,fun hi => ?_⟩
  rw [he,integral_prod _ (h.mpr hi)]
  exact integral_congr_ae (Eventually.of_forall hx)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shift_bound (hh : MemLp u 2 μ) (z : E) :
    shift μ u z ≤ 4*(∫ x, u x ^ 2 ∂μ) := by
  have h1 : Integrable (fun x => u (z+x) ^ 2) μ :=
    (hh.comp_measurePreserving (measurePreserving_add_left μ z)).integrable_sq
  have h : shift μ u z ≤ 2*((∫ x, u (z+x)^2 ∂μ)+(∫ x, u x^2 ∂μ)) := by
    rw [← integral_add h1 hh.integrable_sq,← integral_const_mul]
    apply integral_mono (shift_sq hh z) ((h1.add hh.integrable_sq).const_mul _)
    intro x
    change _ ≤ 2*(u (z+x)^2+u x^2)
    linarith only [sq_nonneg (u (z+x)+u x)]
  rw [integral_add_left_eq_self (fun x => u x^2) z] at h
  linarith only [h]

end NonLocalLib.Application.N4.Conforming
