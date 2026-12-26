module

public import NonLocalLib.Application.F5ContinueCrossing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, tangent-ball curvature. Truncation and far-field continuity

We use the principal value obtained by deleting a ball centered at the
evaluation point. The phase is merely measurable.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Curvature
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Density NonLocalLib.Application.F5.Blowup
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s r t δ : ℝ} {E A : Set (Space n)} {e x p : Space n}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def power (n : ℕ) (s : ℝ) := -(n:ℝ) - s

def cut (s r : ℝ) (z : X) : ℝ := if r ≤ ‖z‖ then ‖z‖ ^ power n s else 0

def phase (E : Set X) (z : X) : ℝ := if z ∈ E then 1 else -1

def truncated (s r : ℝ) (E : Set X) (x : X) := ∫ y, phase E y * cut s r (y-x)

theorem cut_nonneg (s r : ℝ) (z : X) : 0 ≤ cut s r z := by
  unfold cut; split <;> positivity

theorem cut_le (hs : 0 < s) (hr : 0 < r) (z : X) : cut s r z ≤ r ^ power n s := by
  unfold cut; split
  · exact Real.rpow_le_rpow_of_nonpos hr (by assumption) (by unfold power; linarith)
  exact by positivity

theorem cut_mono (s : ℝ) (h : r ≤ t) (z : X) : cut s t z ≤ cut s r z := by
  by_cases hz : t ≤ ‖z‖
  · simp [cut,hz,h.trans hz]
  simpa only [cut,ite_eq_right hz] using cut_nonneg s r z

theorem cut_meas (n : ℕ) (s r : ℝ) : Measurable (cut (n:=n) s r) := by
  unfold cut
  exact Measurable.ite (measurableSet_le measurable_const measurable_norm)
    (by fun_prop) measurable_const

theorem phase_meas (h : MeasurableSet E) : Measurable (phase E) :=
  Measurable.ite h measurable_const measurable_const

theorem phase_abs (E : Set X) (x : X) : |phase E x| = 1 := by
  unfold phase; split <;> simp

variable [NeZero n]

theorem int_cut (hs : 0 < s) (hr : 0 < r) :
    Integrable (cut (n:=n) s r) vol := by
  let w := fun a : ℝ => if r ≤ a then a ^ power n s else 0
  rw [show cut (n:=n) s r = (fun z : X => w ‖z‖) from rfl,integrable_fun_norm_addHaar]
  have hi : IntegrableOn (fun a : ℝ => a^(-1-s)) (Ici r) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) hr
  apply (hi.integrable_indicator measurableSet_Ici).integrableOn.congr_fun _ measurableSet_Ioi
  intro a ha
  change 0 < a at ha
  by_cases h : r ≤ a
  · simp only [indicator_of_mem (show a ∈ Ici r from h),w,ite_eq_left h,smul_eq_mul,
      Space,finrank_euclideanSpace_fin]
    rw [← Real.rpow_natCast,← Real.rpow_add ha,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
      (NeZero.ne n))]
    unfold power
    ring_nf
  simp [w,h]

theorem int_signed (hs : 0 < s) (hr : 0 < r) (he : MeasurableSet E) (x : X) :
    Integrable (fun y => phase E y * cut s r (y-x)) vol := by
  refine ((int_cut (n:=n) hs hr).comp_sub_right x).mono'
    ((phase_meas he).mul ((cut_meas n s r).comp (measurable_id.sub_const x))).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_mul,phase_abs,one_mul,abs_of_nonneg (cut_nonneg _ _ _)]

omit [NeZero n] in
theorem dominate (hs : 0 < s) (hr : 0 < r) (hx : ‖x‖ < r/2) (y : X) :
    cut s r (y-x) ≤ (1/2:ℝ)^power n s * cut s (r/2) y := by
  by_cases hy : r ≤ ‖y-x‖
  · have hy' : r/2 ≤ ‖y‖ := by linarith [norm_sub_le y x]
    have hb : 1/2 * ‖y‖ ≤ ‖y-x‖ := by linarith [norm_sub_norm_le y x]
    simp only [cut,ite_eq_left hy,ite_eq_left hy']
    rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hb (by unfold power; linarith)
  rw [show cut s r (y-x) = 0 by simp [cut,hy]]
  exact mul_nonneg (by positivity) (cut_nonneg _ _ _)

omit [NeZero n] in
theorem cut_at_zero {y : X} (hr : 0 < r) (h : ‖y‖ ≠ r) (s : ℝ) :
    Tendsto (fun x => cut s r (y-x)) (𝓝 0) (𝓝 (cut s r y)) := by
  have ht : Tendsto (fun x => ‖y-x‖) (𝓝 0) (𝓝 ‖y‖) := by
    simpa using (tendsto_const_nhds (x:=y) (f:=𝓝 (0:X))).sub tendsto_id |>.norm
  rcases lt_or_gt_of_ne h with hy|hy
  · rw [show cut s r y = 0 by simp [cut,hy.not_ge]]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (gt_mem_nhds hy)] with x hx
    simp [cut,hx.not_ge]
  rw [show cut s r y = ‖y‖^power n s by simp [cut,hy.le]]
  refine (ht.rpow_const (by left; exact (hr.trans hy).ne')).congr' ?_
  filter_upwards [ht.eventually (lt_mem_nhds hy)] with x hx
  simp [cut,hx.le]

theorem far_continuous (hs : 0 < s) (hr : 0 < r) (he : MeasurableSet E) :
    ContinuousAt (truncated s r E) 0 := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y : X => (1/2:ℝ)^power n s * cut s (r/2) y)
    (Eventually.of_forall fun x => (int_signed hs hr he x).aestronglyMeasurable)
    _ ((int_cut (n:=n) hs (half_pos hr)).const_mul _)
  · have ha : ∀ᵐ y : X ∂vol, ‖y‖ ≠ r := by
      rw [ae_iff]
      simpa [sphere] using (vol).addHaar_sphere (0:X) r
    filter_upwards [ha] with y hy
    simpa using (cut_at_zero hr hy s).const_mul (phase E y)
  filter_upwards [ball_mem_nhds (0:X) (half_pos hr)] with x hx
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_mul,phase_abs,one_mul,abs_of_nonneg (cut_nonneg _ _ _)]
  exact dominate hs hr (mem_ball_zero_iff.mp hx) _

#print axioms far_continuous

end NonLocalLib.Application.F5.Curvature
