module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A jump across one interface for the S01 abstract

The radial density here counts ordered pairs with displacement r > 0.
For the unit jump exactly an interval of length r crosses the interface.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace NonLocalLib.Application.S01

def jump (x : ℝ) : ℝ := if x ≤ 0 then 0 else 1

def crossing (r : ℝ) := ∫ x in (-1 : ℝ)..1, (jump (x + r) - jump x) ^ 2

def capped (ε r : ℝ) := crossing r / max ε r ^ 2

theorem crossing_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : crossing r = r := by
  have eq : (fun x => (jump (x + r) - jump x) ^ 2) =
      (Ioc (-r) 0).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ≤ 0
    · by_cases h : x + r ≤ 0
      · have outside : x ∉ Ioc (-r) 0 := fun h' => by linarith only [h'.1, h]
        simp [jump, h, hx, indicator_of_notMem outside]
      · have inside : x ∈ Ioc (-r) 0 := ⟨by linarith only [h], hx⟩
        simp [jump, h, hx, indicator_of_mem inside]
    · have h : ¬ x + r ≤ 0 := by linarith only [hx, hr.1]
      simp [jump, h, hx]
  have sub : Ioc (-r) 0 ⊆ Ioc (-1) 1 := Ioc_subset_Ioc (neg_le_neg hr.2) zero_le_one
  unfold crossing
  rw [eq, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left sub,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr hr.1), intervalIntegral.integral_const]
  simp

theorem threshold (s : ℝ) :
    IntegrableOn (fun r => r ^ (-1 - 2 * s) * crossing r) (Ioo (0 : ℝ) 1) ↔ s < 1 / 2 := by
  have eq : EqOn (fun r => r ^ (-1 - 2 * s) * crossing r)
      (fun r => r ^ (-2 * s)) (Ioo (0 : ℝ) 1) := by
    intro r hr
    dsimp only
    rw [crossing_eq (Ioo_subset_Icc_self hr), ← Real.rpow_add_one hr.1.ne']
    congr 1
    ring
  rw [integrableOn_congr_fun eq measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

theorem cap_formula {ε : ℝ} (hε : 0 < ε) (h : ε ≤ 1) :
    IntervalIntegrable (capped ε) volume 0 1 ∧
      (∫ r in (0 : ℝ)..1, capped ε r) = 1 / 2 - Real.log ε := by
  have cont : ContinuousOn (capped ε) (Icc 0 1) := by
    have denom (r : ℝ) (_ : r ∈ Icc (0 : ℝ) 1) : max ε r ^ 2 ≠ 0 :=
      (sq_pos_of_pos (hε.trans_le (le_max_left _ _))).ne'
    apply ContinuousOn.congr (f := fun r => r / max ε r ^ 2)
      (continuousOn_id.div (Continuous.continuousOn (by fun_prop)) denom)
    intro r hr
    simp only [capped, crossing_eq hr]
  have low : IntervalIntegrable (capped ε) volume 0 1 := cont.intervalIntegrable_of_Icc (a := 0) (b := 1) zero_le_one
  have left : (∫ r in (0 : ℝ)..ε, capped ε r) = 1 / 2 := by
    calc
      _ = ∫ r in (0 : ℝ)..ε, r / ε ^ 2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hε.le]
        intro r hr
        simp only [capped, crossing_eq (show r ∈ Icc (0 : ℝ) 1 from
          ⟨hr.1, hr.2.trans h⟩), max_eq_left hr.2]
      _ = _ := by rw [intervalIntegral.integral_div, integral_id]; field_simp; ring
  have right : (∫ r in ε..1, capped ε r) = -Real.log ε := by
    calc
      _ = ∫ r in ε..1, r⁻¹ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h]
        intro r hr
        have pos := hε.trans_le hr.1
        simp only [capped, crossing_eq (show r ∈ Icc (0 : ℝ) 1 from
          ⟨pos.le, hr.2⟩), max_eq_right hr.1]
        field_simp
      _ = _ := by rw [integral_inv_of_pos hε zero_lt_one, one_div, Real.log_inv]
  refine ⟨low, ?_⟩
  have l : IntervalIntegrable (capped ε) volume 0 ε :=
    (cont.mono (Icc_subset_Icc_right h)).intervalIntegrable_of_Icc hε.le
  have r : IntervalIntegrable (capped ε) volume ε 1 :=
    (cont.mono (Icc_subset_Icc_left hε.le)).intervalIntegrable_of_Icc h
  rw [← intervalIntegral.integral_add_adjacent_intervals l r, left, right, sub_eq_add_neg]

-- claim: S01-result-1@1
/-- Abstract-only one-dimensional model of a nonconforming jump. Its
fractional energy density is integrable exactly below order one half.
Capping the critical inverse-square interaction makes the jump admissible
at each positive cutoff, but the energy diverges logarithmically as the
cutoff disappears. The specific DG spaces, cutoff and convergence theorem
of the paper have not been verified. -/
theorem jump_energy :
    (∀ s : ℝ, IntegrableOn (fun r => r ^ (-1 - 2 * s) * crossing r)
      (Ioo (0 : ℝ) 1) ↔ s < 1 / 2) ∧
    (∀ ε ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (capped ε) volume 0 1 ∧
      (∫ r in (0 : ℝ)..1, capped ε r) = 1 / 2 - Real.log ε) ∧
      Tendsto (fun ε => ∫ r in (0 : ℝ)..1, capped ε r) (𝓝[>] 0) atTop := by
  refine ⟨threshold, fun _ h => cap_formula h.1 h.2, ?_⟩
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    tendsto_atBot.mp Real.tendsto_log_nhdsGT_zero (1 / 2 - b)] with ε h hb
  rw [(cap_formula h.1 h.2).2]
  linarith only [hb]

#print axioms jump_energy

end NonLocalLib.Application.S01
