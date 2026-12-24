module

public import NonLocalLib.Kernel.BondScale
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional jump energy on the real line

Use the positive-displacement half of the whole-line fractional
seminorm. A finite mesh gives a linear upper bound on the integrated
squared translation error. Two separated one-sided values give a
linear lower bound, without assuming the function is constant there.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace NonLocalLib.Kernel.BondScale

variable {u : ℝ → ℝ} {s M a b c t : ℝ}

def HalfEnergy (u : ℝ → ℝ) (s : ℝ) : Prop :=
  IntegrableOn (fun t : ℝ => t ^ (-1 - 2 * s) * shift univ u t) (Ioi 0)

structure MeshStep (u : ℝ → ℝ) (nodes : Finset ℝ) (M : ℝ) : Prop where
  bound : ∀ x, |u x| ≤ M
  change : ∀ x y, x ≤ y → u x ≠ u y → ∃ a ∈ nodes, x ≤ a ∧ a ≤ y

/-- The positive-displacement translation error is bounded by the
total width of the strips touching a node times the largest squared jump. -/
theorem MeshStep.shift_le {nodes : Finset ℝ} (mesh : MeshStep u nodes M)
    (hu : Square u) (ht : 0 < t) :
    shift univ u t ≤ (nodes.card * (2 * M) ^ 2 : ℝ) * t := by
  let win (a : ℝ) := (Icc (a - t) a).indicator (fun _ => (2 * M) ^ 2)
  have integ (a : ℝ) : Integrable (win a) :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have eval (a : ℝ) : (∫ x, win a x) = t * (2 * M) ^ 2 := by
    unfold win
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc, sub_sub_cancel, max_eq_left ht.le]
  calc
    shift univ u t ≤ ∫ x, ∑ a ∈ nodes, win a x := by
      apply integral_mono (hu.integrable MeasurableSet.univ _)
        (integrable_finsetSum nodes (fun a _ => integ a))
      intro x
      have pos (a : ℝ) (_ : a ∈ nodes) : 0 ≤ win a x := by
        unfold win
        exact indicator_nonneg (fun _ _ => sq_nonneg _) _
      simp only [increment, mem_univ, and_self, ↓reduceIte]
      by_cases eq : u x = u (x + t)
      · rw [eq, sub_self, zero_pow (by decide : 2 ≠ 0)]
        exact Finset.sum_nonneg pos
      obtain ⟨a, ha, low, high⟩ := mesh.change x (x + t) (le_add_of_nonneg_right ht.le) eq
      refine le_trans ?_ (Finset.single_le_sum pos ha)
      have inside : x ∈ Icc (a - t) a := ⟨sub_le_iff_le_add.mpr high, low⟩
      have bound := (abs_sub _ _).trans (add_le_add (mesh.bound (x + t)) (mesh.bound x))
      rw [← two_mul] at bound
      rw [show win a x = (2 * M) ^ 2 from indicator_of_mem inside _, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) bound _
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ => integ a)]
      simp only [eval, Finset.sum_const, nsmul_eq_mul]
      ring

private theorem combine {s t : ℝ} (ht : 0 < t) (C : ℝ) :
    t ^ (-1 - 2 * s) * (C * t) = C * t ^ (-2 * s) := by
  rw [mul_left_comm, ← Real.rpow_add_one ht.ne']
  congr 2
  ring

theorem half_of_bound (hu : Square u) (hs : 0 < s) (small : s < 1 / 2)
    {C : ℝ} (bound : ∀ t, 0 < t → shift univ u t ≤ C * t) :
    HalfEnergy u s := by
  let f := fun t : ℝ => t ^ (-1 - 2 * s) * shift univ u t
  have meas : Measurable f :=
    (measurable_id.pow_const _).mul (hu.meas_shift MeasurableSet.univ)
  have h (t : ℝ) (ht : 0 < t) : ‖f t‖ = f t :=
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (shift_nonneg _ _ _))
  have low : IntegrableOn f (Ioo 0 1) := by
    have r : IntegrableOn (fun t : ℝ => t ^ (-2 * s)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine (r.integrable.const_mul C).mono' meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [h t ht.1]
    change _ ≤ C * t ^ (-2 * s)
    rw [← combine ht.1]
    exact mul_le_mul_of_nonneg_left (bound t ht.1) (Real.rpow_nonneg ht.1.le _)
  have high : IntegrableOn f (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have r : IntegrableOn (fun t : ℝ => t ^ (-1 - 2 * s)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine (r.integrable.mul_const (4 * mass u)).mono' meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := zero_lt_one.trans ht
    rw [h t ht']
    exact mul_le_mul_of_nonneg_left (shift_bound hu MeasurableSet.univ t)
      (Real.rpow_nonneg ht'.le _)
  apply (low.union high).mono_set
  intro t ht
  exact (lt_or_ge t 1).imp (fun e => ⟨ht, e⟩) id

/-- Values separated across an interface force at least a linear
translation cost even if there are additional oscillations elsewhere. -/
theorem lower_of_separation (hu : Square u) {ρ d : ℝ} (sep :
    ∀ x ∈ Ioo (a - ρ) a, ∀ y ∈ Ioo a (a + ρ), d ≤ |u y - u x|)
    (hd : 0 < d) (ht : 0 < t) (small : t < ρ) :
    d ^ 2 * t ≤ shift univ u t := by
  let win := (Ioo (a - t) a).indicator (fun _ => d ^ 2)
  have integ : Integrable win :=
    (integrableOn_const (measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  have val : (∫ x, win x) = d ^ 2 * t := by
    unfold win
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo, sub_sub_cancel, max_eq_left ht.le, mul_comm]
  rw [← val]
  apply integral_mono integ (hu.integrable MeasurableSet.univ _)
  intro x
  simp only [increment, mem_univ, and_self, ↓reduceIte]
  by_cases h : x ∈ Ioo (a - t) a
  · have r := sep x ⟨by linarith [h.1], h.2⟩ (x + t)
      ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [show win x = d ^ 2 from indicator_of_mem h _, ← sq_abs (u (x + t) - u x)]
    exact pow_le_pow_left₀ hd.le r 2
  · rw [show win x = 0 from indicator_of_notMem h _]
    exact sq_nonneg _

theorem HalfEnergy.lt_half (energy : HalfEnergy u s) {ρ d : ℝ}
    (hr : 0 < ρ) (hd : 0 < d)
    (lower : ∀ t, 0 < t → t < ρ → d * t ≤ shift univ u t) :
    s < 1 / 2 := by
  have restricted := IntegrableOn.mono_set energy (show Ioo 0 ρ ⊆ Ioi 0 from Ioo_subset_Ioi_self)
  have r : IntegrableOn (fun t : ℝ => t ^ (-2 * s)) (Ioo 0 ρ) := by
    refine (restricted.integrable.const_mul d⁻¹).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    have cmp := mul_le_mul_of_nonneg_left (lower t ht.1 ht.2)
      (Real.rpow_nonneg ht.1.le (-1 - 2 * s))
    rw [combine ht.1] at cmp
    exact (le_inv_mul_iff₀ hd).mpr cmp
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp r
  linarith

/-- Distinct one-sided limits always exclude fractional order at least one half. -/
theorem HalfEnergy.lt_half_of_jump (energy : HalfEnergy u s) (hu : Square u)
    (left : Tendsto u (𝓝[<] a) (𝓝 b)) (right : Tendsto u (𝓝[>] a) (𝓝 c))
    (diff : b ≠ c) : s < 1 / 2 := by
  let d := dist b c / 3
  have pos : 0 < d := div_pos (dist_pos.mpr diff) (by norm_num)
  obtain ⟨l, hl, le⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (left (Metric.ball_mem_nhds _ pos))
  obtain ⟨r, hr, re⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (right (Metric.ball_mem_nhds _ pos))
  let ρ := min (a - l) (r - a)
  have rho : 0 < ρ := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  refine energy.lt_half rho (sq_pos_of_pos pos) ?_
  intro t ht small
  refine lower_of_separation (a := a) hu ?_ pos ht small
  intro x hx y hy
  have low : dist (u x) b < d := Metric.mem_ball.mp
    (le (show x ∈ Ioo l a from ⟨by linarith [hx.1, show ρ ≤ a - l from min_le_left _ _], hx.2⟩))
  have high : dist (u y) c < d := Metric.mem_ball.mp
    (re (show y ∈ Ioo a r from ⟨hy.1, by linarith [hy.2, show ρ ≤ r - a from min_le_right _ _]⟩))
  rw [← Real.dist_eq]
  rw [dist_comm] at low
  have eq : 3 * d = dist b c := by unfold d; ring
  linarith only [dist_triangle b (u x) c, dist_triangle (u x) (u y) c,
    dist_comm (u x) (u y), low, high, eq]

theorem shift_neg (u : ℝ → ℝ) (t : ℝ) :
    shift univ u (-t) = shift univ u t := by
  unfold shift
  rw [← integral_add_right_eq_self (fun x => increment univ u (-t) x ^ 2) t]
  apply integral_congr_ae
  filter_upwards with x
  simp only [increment, mem_univ, and_self, ↓reduceIte, add_neg_cancel_right]
  ring

/-- Passing to one orientation of the displacement loses no integrability. -/
theorem half_iff :
    HalfEnergy u s ↔ Integrable (fun t : ℝ => |t| ^ (-1 - 2 * s) * shift univ u t) := by
  let g := (Ioi (0 : ℝ)).indicator (fun t : ℝ => t ^ (-1 - 2 * s) * shift univ u t)
  constructor
  · intro h
    have hg : Integrable g := IntegrableOn.integrable_indicator h measurableSet_Ioi
    refine (hg.add hg.comp_neg).congr ?_
    filter_upwards with t
    change g t + g (-t) = _
    unfold g
    rcases lt_trichotomy t 0 with neg | rfl | pos
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from not_lt.mpr neg.le),
        indicator_of_mem (show -t ∈ Ioi 0 from neg_pos.mpr neg),
        zero_add, abs_of_neg neg, shift_neg]
    · simp [shift_zero]
    · rw [indicator_of_mem (show t ∈ Ioi 0 from pos),
        indicator_of_notMem (show -t ∉ Ioi 0 from not_lt.mpr (neg_nonpos.mpr pos.le)),
        add_zero, abs_of_pos pos]
  · intro h
    exact (h.integrableOn.congr_fun (fun t (ht : t ∈ Ioi 0) => by
      dsimp only
      rw [abs_of_pos ht]) measurableSet_Ioi)

end NonLocalLib.Kernel.BondScale
