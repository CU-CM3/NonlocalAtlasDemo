module

public import NonLocalLib.Application.L1SignedSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# L1 · The whole-space correction norm controls every unsigned row

Use half of each Bernstein coefficient as in (3.12). Translation
invariance and restriction of volume give the L¹ term in (3.10).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.L1.Constrained
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

open NonLocalLib.Kernel.KernelPerturbation Metric
variable {d n : ℕ} {δ : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def learned (d n : ℕ) (δ : ℝ) (D : ℕ → ℝ) :=
  (correction δ n d (fun i => D i / 2) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)

theorem coeff_limit (D : ℕ → ℝ) (n : ℕ) :
    ∃ H : ℝ, ∀ i ≤ n, |D i / 2| ≤ H := by
  refine ⟨∑ i ∈ Finset.range (n+1), |D i / 2|, fun i hi => ?_⟩
  exact Finset.single_le_sum (f:=fun j => |D j / 2|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem base_rows {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hd : 0 < δ) (D : ℕ → ℝ) (n : ℕ) :
    ∃ B, Rows (volume.restrict Ω) (learned d n δ D) B B := by
  obtain ⟨H,h⟩ := coeff_limit D n
  exact ⟨_,correction_rows hd h d⟩

theorem global_row_integrable (hd : 0 < δ) (D : ℕ → ℝ) (n : ℕ) (x : E) :
    Integrable (learned d n δ D x) := by
  obtain ⟨H,h⟩ := coeff_limit D n
  let _ : IsFiniteMeasure (volume.restrict (closedBall x δ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x δ).measure_lt_top⟩
  obtain ⟨B,b⟩ := base_rows (Ω:=closedBall x δ) hd D n
  have a : IntegrableOn (learned d n δ D x) (closedBall x δ) := by
    have e : Measurable (fun y : E => (x,y)) := measurable_const.prodMk measurable_id
    have hm := b.measurable.comp e
    change Measurable (learned d n δ D x) at hm
    have bd (y : E) : ‖learned d n δ D x y‖ ≤ H / δ^(d+2) := correction_bound hd h d x y
    exact Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ bd)
  convert a.integrable_indicator measurableSet_closedBall using 1
  funext y
  by_cases e : y ∈ closedBall x δ
  · rw [indicator_of_mem e]
  rw [indicator_of_notMem e,learned,correction,ite_eq_right]
  exact fun h => e (mem_closedBall.mpr (by rwa [dist_comm]))

def mass (d n : ℕ) (δ : ℝ) (D : ℕ → ℝ) :=
  ∫ y, |learned d n δ D 0 y|

theorem radial_row {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hd : 0 < δ) (D : ℕ → ℝ) {G : ℝ}
    (hs : ∀ᵐ x ∂volume.restrict Ω, |∫ y in Ω, learned d n δ D x y| ≤ G) :
    Rows (volume.restrict Ω) (learned d n δ D) (mass d n δ D) G := by
  obtain ⟨B,b⟩ := base_rows (Ω:=Ω) hd D n
  refine ⟨b.measurable,b.symmetric,b.integrable,ae_of_all _ ?_,hs⟩
  intro x
  refine le_trans (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun y => abs_nonneg _)) (global_row_integrable hd D n x).abs) ?_
  have a (y : E) : learned d n δ D x y = learned d n δ D 0 (y-x) := by
    simp only [learned,correction,dist_comm x y,dist_eq_norm,zero_sub,norm_neg]
  simp_rw [a]
  exact le_of_eq (integral_sub_right_eq_self (fun y => |learned d n δ D 0 y|) x)

end NonLocalLib.Application.L1.Constrained
