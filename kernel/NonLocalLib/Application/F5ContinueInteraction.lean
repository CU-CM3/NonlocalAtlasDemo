module

public import NonLocalLib.Application.F5ContinueSpherical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, convergence of the directed interactions

Use the actual variational interaction from the density proof. Only
interactions known to be finite are converted to real integrals.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Curvature
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Density NonLocalLib.Application.F5.Blowup
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s r t δ : ℝ} {E A B : Set (Space n)} {e x p : Space n}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def raw (s : ℝ) (z : X × X) := ‖z.2-z.1‖ ^ power n s

theorem raw_meas (s : ℝ) : Measurable (raw (n:=n) s) := by unfold raw; fun_prop

theorem raw_nonneg (s : ℝ) (z : X × X) : 0 ≤ raw s z := by unfold raw; positivity

theorem inter_eq (s : ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    interaction s A B = ∫⁻ z, ENNReal.ofReal (raw s z) ∂((vol).restrict A).prod ((vol).restrict B) := by
  rw [Measure.prod_restrict,← lintegral_indicator (hA.prod hB)]
  unfold interaction
  refine lintegral_congr fun z => ?_
  simp [directed,raw,indicator,power,norm_sub_rev z.2 z.1]

theorem int_raw (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : interaction s A B ≠ ∞) :
    Integrable (raw s) (((vol).restrict A).prod ((vol).restrict B)) := by
  refine ⟨(raw_meas s).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (raw_nonneg s)),← inter_eq s hA hB]
  exact hf.lt_top

theorem int_smaller (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : interaction s A B ≠ ∞) (r : ℝ) :
    Integrable (fun z : X × X => cut s r (z.2-z.1)) (((vol).restrict A).prod ((vol).restrict B)) := by
  refine (int_raw hA hB hf).mono'
    ((cut_meas n s r).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (cut_nonneg _ _ _)]
  unfold cut
  split
  · exact le_rfl
  exact raw_nonneg _ _

theorem interaction_limit (hs : 0 < s) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : interaction s A B ≠ ∞) :
    Tendsto (fun r : ℝ => ∫ x in A, ∫ y in B, cut s r (y-x))
      (𝓝[>] 0) (𝓝 (interaction s A B).toReal) := by
  have hi := int_raw hA hB hf
  have heq : (interaction s A B).toReal = ∫ z, raw s z ∂((vol).restrict A).prod ((vol).restrict B) := by
    rw [inter_eq _ hA hB,integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (raw_nonneg s)) hi.aestronglyMeasurable]
  rw [heq,show (fun r : ℝ => ∫ x in A, ∫ y in B, cut s r (y-x)) =
    (fun r => ∫ z : X × X, cut s r (z.2-z.1) ∂((vol).restrict A).prod ((vol).restrict B)) by
      funext r
      rw [integral_prod _ (int_smaller hA hB hf r)]]
  refine tendsto_integral_filter_of_dominated_convergence (raw s)
    (Eventually.of_forall fun r => (int_smaller hA hB hf r).aestronglyMeasurable) ?_ hi ?_
  · refine Eventually.of_forall fun r => Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (cut_nonneg _ _ _)]
    unfold cut; split
    · exact le_rfl
    exact raw_nonneg _ _
  refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
  rcases eq_or_ne (z.2-z.1) 0 with h|h
  · have hn : power n s ≠ 0 := by unfold power; linarith
    exact Eventually.of_forall fun r => by simp [cut,raw,h,Real.zero_rpow hn]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (norm_pos_iff.mpr h))] with r hr
  simp [cut,raw,hr.le]

theorem smaller (s : ℝ) {A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') :
    interaction s A B ≤ interaction s A' B' := by
  refine lintegral_mono fun z => ?_
  by_cases h : z.1 ∈ A ∧ z.2 ∈ B
  · simp [directed,indicator,h.1,h.2,hA h.1,hB h.2]
  simp [directed,indicator,h]

theorem ball_interaction (s : ℝ) (p : X) (r : ℝ) :
    interaction s (ball p r) (ball p r)ᶜ = perimeter s (ball 0 r) (ball (0:X) r) := by
  unfold interaction perimeter
  rw [← lintegral_add_left_eq_self (directed s (ball p r) (ball p r)ᶜ) (p,p)]
  refine lintegral_congr fun z => ?_
  by_cases h : ‖z.1‖ < r <;> simp [directed,pairs,indicator,h]

variable [NeZero n]

theorem ball_finite (hs : 0 < s) (hs' : s < 1) (hr : 0 < r) (p : X) :
    interaction s (ball p r) (ball p r)ᶜ ≠ ∞ := by
  rw [ball_interaction,← dilate_unit hr n,perimeter_dilate hr s measurableSet_ball measurableSet_ball]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (NonLocalLib.Application.F5Control.finite_ball hs hs' le_rfl)

#print axioms interaction_limit
#print axioms ball_finite

end NonLocalLib.Application.F5.Curvature
