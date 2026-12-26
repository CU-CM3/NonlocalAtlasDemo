module

public import NonLocalLib.Application.F5ContinueInteraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# F5, testing the variational inequality with a spherical cap

A pair internal to the added set contributes at most zero after
exchanging the variables. All other pairs are precisely the directed
interactions in the supersolution inequality.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Curvature
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s r t δ : ℝ} {E A B Ω : Set (Space n)} {e x p : Space n}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def calibrate (E A : Set X) (p x y : X) := if y ∈ A then order p x y else phase E y

theorem cal_abs (E A : Set X) (p x y : X) : |calibrate E A p x y|=1 := by
  unfold calibrate
  split
  · exact order_abs _ _ _
  exact phase_abs _ _

theorem cal_meas (he : MeasurableSet E) (hA : MeasurableSet A) (p x : X) :
    Measurable (calibrate E A p x) :=
  Measurable.ite hA (order_meas p x) (phase_meas he)

theorem above_phase (ha : A ⊆ Eᶜ) (p x y : X) : phase E y ≤ calibrate E A p x y := by
  unfold calibrate
  split
  next hy =>
    rw [phase,ite_eq_right (ha hy)]
    exact (abs_le.mp (order_abs _ _ _).le).1
  exact le_rfl

theorem above_order (hx : x ∈ ball p t) (E : Set X) (y : X) :
    order p x y ≤ calibrate E (ball p t \ E) p x y := by
  by_cases h : y ∈ ball p t \ E
  · simp [calibrate,h]
  rw [calibrate,ite_eq_right h]
  by_cases he : y ∈ E
  · rw [phase,ite_eq_left he]
    exact (abs_le.mp (order_abs _ _ _).le).2
  have hy : ¬ ‖y-p‖ < ‖x-p‖ := by
    intro hh
    apply h
    refine ⟨?_,he⟩
    rw [mem_ball,dist_eq_norm] at hx ⊢
    exact hh.trans hx
  rw [phase,ite_eq_right he,order,ite_eq_right hy]

def pair (s r : ℝ) (p : X) (z : X × X) := order p z.1 z.2 * cut s r (z.2-z.1)

theorem pair_meas (s r : ℝ) (p : X) : Measurable (pair s r p) := by
  apply Measurable.mul
  · unfold order
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      measurable_const measurable_const
  exact (cut_meas n s r).comp (measurable_snd.sub measurable_fst)

theorem int_pair (hs : 0 < s) (hr : 0 < r) (haf : vol A ≠ ∞) (p : X) :
    Integrable (pair s r p) (((vol).restrict A).prod ((vol).restrict A)) := by
  have : IsFiniteMeasure ((vol).restrict A) := ⟨by simpa using haf.lt_top⟩
  refine Integrable.of_bound (pair_meas s r p).aestronglyMeasurable (r^power n s)
    (Eventually.of_forall fun z => ?_)
  rw [pair,Real.norm_eq_abs,abs_mul,order_abs,one_mul,abs_of_nonneg (cut_nonneg _ _ _)]
  exact cut_le hs hr _

theorem pair_nonpos (hs : 0 < s) (hr : 0 < r) (haf : vol A ≠ ∞) (p : X) :
    (∫ x in A, ∫ y in A, order p x y * cut s r (y-x)) ≤ 0 := by
  let μ := ((vol).restrict A).prod ((vol).restrict A)
  have hi := int_pair hs hr haf p
  have hi' : Integrable (fun z : X × X => pair s r p z.swap) μ := hi.swap
  have h : ∀ z : X × X, pair s r p z ≤ - pair s r p z.swap := by
    intro z
    simp only [pair,Prod.fst_swap,Prod.snd_swap,← neg_mul]
    rw [show cut s r (z.1-z.2) = cut s r (z.2-z.1) by simp [cut,norm_sub_rev z.1 z.2]]
    exact mul_le_mul_of_nonneg_right (order_reverse _ _ _) (cut_nonneg _ _ _)
  have hh := integral_mono hi hi'.neg h
  change (∫ z, pair s r p z ∂μ) ≤ ∫ z, -pair s r p z.swap ∂μ at hh
  rw [integral_neg,integral_prod _ hi,integral_prod_symm _ hi'] at hh
  change (∫ x in A, ∫ y in A, order p x y * cut s r (y-x)) ≤
    -(∫ x in A, ∫ y in A, order p x y * cut s r (y-x)) at hh
  linarith

variable [NeZero n]

theorem split_calibration (hs : 0 < s) (hr : 0 < r) (he : MeasurableSet E)
    (hA : MeasurableSet A) (ha : A ⊆ Eᶜ) (p x : X) :
    (∫ y, calibrate E A p x y * cut s r (y-x)) =
      (∫ y in E, cut s r (y-x)) - (∫ y in Eᶜ \ A, cut s r (y-x)) +
        ∫ y in A, order p x y * cut s r (y-x) := by
  let g := fun y : X => cut s r (y-x)
  let f := fun y : X => order p x y * cut s r (y-x)
  have hgi : Integrable g vol := (int_cut hs hr).comp_sub_right x
  have hfi : Integrable f vol := int_weight (order_meas p x) (order_abs p x) hs hr x
  have hb := he.compl.diff hA
  have heq : (fun y => calibrate E A p x y * cut s r (y-x)) =
      fun y => E.indicator g y - (Eᶜ \ A).indicator g y + A.indicator f y := by
    funext y
    by_cases hy : y ∈ A
    · have hy' : y ∉ E := ha hy
      simp [calibrate,hy,hy',f]
    by_cases hy' : y ∈ E <;> simp [calibrate,hy,phase,hy',g]
  rw [heq,integral_add ((hgi.indicator he).sub' (hgi.indicator hb)) (hfi.indicator hA),
    integral_sub (hgi.indicator he) (hgi.indicator hb),integral_indicator he,
    integral_indicator hb,integral_indicator hA]

theorem average_bound (hs : 0 < s) (hr : 0 < r) (he : MeasurableSet E)
    (hA : MeasurableSet A) (ha : A ⊆ Eᶜ) (haf : vol A ≠ ∞)
    (hf : interaction s A E ≠ ∞) (hf' : interaction s A (Eᶜ \ A) ≠ ∞)
    {b : ℝ} (h : ∀ x ∈ A, b ≤ ∫ y, calibrate E A p x y * cut s r (y-x)) :
    (vol).real A * b ≤ (∫ x in A, ∫ y in E, cut s r (y-x)) -
      ∫ x in A, ∫ y in Eᶜ \ A, cut s r (y-x) := by
  have h₁ := (int_smaller hA he hf r).integral_prod_left
  have h₂ := (int_smaller hA (he.compl.diff hA) hf' r).integral_prod_left
  have h₃ := (int_pair hs hr haf p).integral_prod_left
  have hh := integral_mono_ae (integrableOn_const (C:=b) haf) ((h₁.sub h₂).add h₃) (by
    filter_upwards [ae_restrict_mem hA] with x hx
    have h' := h x hx
    rw [split_calibration hs hr he hA ha] at h'
    exact h')
  rw [setIntegral_const,smul_eq_mul,integral_add' (h₁.sub h₂) h₃,integral_sub' h₁ h₂] at hh
  exact hh.trans (add_le_of_nonpos_right (pair_nonpos hs hr haf p))

theorem average_obstruction (hs : 0 < s) (he : MeasurableSet E)
    (hA : MeasurableSet A) (ha : A ⊆ Eᶜ) (haf : vol A ≠ ∞) (hap : 0 < vol A)
    (hf' : interaction s A (Eᶜ \ A) ≠ ∞)
    (hsup : interaction s A E ≤ interaction s A (Eᶜ \ A))
    {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ A, b ≤ ∫ y, calibrate E A p x y * cut s r (y-x)) :
    False := by
  have hf := ne_top_of_le_ne_top hf' hsup
  have hlim := (interaction_limit hs hA he hf).sub
    (interaction_limit hs hA (he.compl.diff hA) hf')
  have hle : (vol).real A * b ≤ (interaction s A E).toReal -
      (interaction s A (Eᶜ \ A)).toReal := by
    apply ge_of_tendsto hlim
    filter_upwards [h,self_mem_nhdsWithin] with r h' hr
    exact average_bound hs hr he hA ha haf hf hf' h'
  have hvol : 0 < (vol).real A := ENNReal.toReal_pos hap.ne' haf
  exact (mul_pos hvol hb).not_ge (hle.trans (sub_nonpos.mpr (ENNReal.toReal_mono hf' hsup)))

#print axioms average_obstruction

end NonLocalLib.Application.F5.Curvature
