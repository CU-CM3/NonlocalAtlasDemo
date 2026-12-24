module

public import NonLocalLib.Application.N2Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

open scoped Pointwise

omit [Nontrivial E] in
section

def leaving (A : Set E) (z : E) := A \ ((fun x => x+z) ⁻¹' A)

variable {A : Set E} {r : ℝ} {c : E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem leaving_meas (s : MeasurableSet A) (z : E) : MeasurableSet (leaving A z) :=
  s.diff ((measurable_id.add_const z) s)

/-- Contracting a convex cell about its inball center gives a common
subset of the cell and a small translate. -/
theorem overlap_cell (s : MeasurableSet A) (finite : volume A ≠ ⊤)
    (cv : Convex ℝ A) (ball_in : ball c r ⊆ A) (rp : 0 < r)
    (z : E) (pos : 0 < ‖z‖) (small : 2 * ‖z‖ ≤ r) :
    volume.real (leaving A z) ≤ (finrank ℝ E : ℝ) * (2 * ‖z‖ / r) * volume.real A := by
  let t := 2 * ‖z‖ / r
  have tp : 0 < t := by unfold t; positivity
  have tm : t ≤ 1 := (div_le_one rp).mpr small
  have hm : 0 ≤ 1-t := sub_nonneg.mpr tm
  let B := (fun x : E => x + z) ⁻¹' A
  have b : MeasurableSet B := (measurable_id.add_const z) s
  have c' : c + t⁻¹ • z ∈ A := by
    apply ball_in
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr tp).le, ← div_eq_inv_mul, div_lt_iff₀ tp]
    unfold t
    field_simp
    linarith
  have sub : (1-t) • A ⊆ (fun x => x + t • c) ⁻¹' (A ∩ B) := by
    rintro _ ⟨x, hx, rfl⟩
    constructor
    · exact cv hx (ball_in (mem_ball_self rp)) hm tp.le (by ring)
    · have h := cv hx c' hm tp.le (show 1-t+t = 1 by ring)
      rw [smul_add, smul_inv_smul₀ tp.ne', ← add_assoc] at h
      exact h
  have mp := (measurePreserving_add_right volume (t • c)).measure_preimage
    (s.inter b).nullMeasurableSet
  have bd := measureReal_mono sub (mp.trans_ne (measure_ne_top_of_subset inter_subset_left finite))
  rw [Measure.real, Measure.addHaar_smul_of_nonneg volume hm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Measure.real, mp] at bd
  have est : (1-t) ^ finrank ℝ E * volume.real A ≤ volume.real (A ∩ B) := bd
  have Bern := mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow (show -(2:ℝ) ≤ -t by linarith) (finrank ℝ E))
    (measureReal_nonneg (μ := volume) (s := A))
  rw [← sub_eq_add_neg] at Bern
  have eq := measureReal_inter_add_sdiff (μ := volume) (s := A) b finite
  change volume.real (A \ B) ≤ (finrank ℝ E : ℝ) * t * volume.real A
  linarith only [eq, est, Bern]

theorem leaving_bound (s : MeasurableSet A) (finite : volume A ≠ ⊤)
    (cv : Convex ℝ A) (ball_in : ball c r ⊆ A) (rp : 0 < r)
    {d h L : ℝ} (hp : 0 ≤ h) (lp : 0 ≤ L) (dp : 0 ≤ d) (dh : d ≤ h)
    (dr : d ≤ L * r) (z : E) :
    d ^ 2 * volume.real (leaving A z) ≤
      2 * (finrank ℝ E + 1 : ℝ) * L * h * ‖z‖ * volume.real A := by
  let n := (finrank ℝ E : ℝ)
  have np : 0 ≤ n := by unfold n; positivity
  have vp : 0 ≤ volume.real A := measureReal_nonneg
  have a : volume.real (leaving A z) ≤ (n+1) * (2 * ‖z‖ / r) * volume.real A := by
    by_cases hz : z = 0
    · simp [hz, leaving]
    rcases le_total (2 * ‖z‖) r with small | big
    · refine (overlap_cell s finite cv ball_in rp z (norm_pos_iff.mpr hz) small).trans ?_
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    · refine (measureReal_mono (show leaving A z ⊆ A from sdiff_subset) finite).trans ?_
      exact le_mul_of_one_le_left vp (one_le_mul_of_one_le_of_one_le
        (by linarith) ((one_le_div rp).mpr big))
  calc
    _ ≤ (L * r) * h * ((n+1) * (2 * ‖z‖ / r) * volume.real A) := by
      rw [sq]
      exact mul_le_mul (mul_le_mul dr dh dp (by positivity)) a measureReal_nonneg (by positivity)
    _ = _ := by
      unfold n
      field_simp

end

end NonLocalLib.Application.N2
