module

public import NonLocalLib.Application.E8Green
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# E8 · Green potentials and the weighted comparison identity

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Only the positive symmetric kernel and row bounds are used. These
are made explicit, independently of the two operator realizations.
The symmetry argument is (31) for bounded test data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

def potential (μ : Measure X) (G : X → X → ℝ) (f : X → ℝ) (x : X) :=
  ∫ y, G x y * f y ∂μ

structure Green (μ : Measure X) (G : X → X → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  meas : Measurable (Function.uncurry G)
  nonneg : ∀ x y, 0 ≤ G x y
  positive : ∀ x, ∀ᵐ y ∂μ, 0 < G x y
  symm : ∀ x y, G x y = G y x
  row : ∀ x, Integrable (G x) μ
  total : ∀ x, (∫ y, G x y ∂μ) ≤ K
  tight : ∀ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ x, (∫ y, max (G x y-B) 0 ∂μ) ≤ ε

structure Box (f : X → ℝ) (M : ℝ) : Prop where
  meas : Measurable f
  val : ∀ x, f x ∈ Icc (0:ℝ) M

theorem Box.integrable (hf : Box f M) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  refine (integrable_const M).mono' hf.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hf.val x).1]
  exact (hf.val x).2

theorem Box.norm (hf : Box f M) (x : X) : ‖f x‖ ≤ M :=
  (Real.norm_of_nonneg (hf.val x).1).le.trans (hf.val x).2

omit [IsFiniteMeasure μ] in
theorem Green.pair (h : Green μ G K) (hf : Box f M) (x : X) :
    Integrable (fun y => G x y * f y) μ :=
  (h.row x).mul_bdd hf.meas.aestronglyMeasurable (Eventually.of_forall hf.norm)

omit [IsFiniteMeasure μ] in
theorem Green.up (h : Green μ G K) (hf : Box f M) (hg : Box g B) (hle : f ≤ g)
    (x : X) : potential μ G f x ≤ potential μ G g x :=
  integral_mono (h.pair hf x) (h.pair hg x)
    (fun y => mul_le_mul_of_nonneg_left (hle y) (h.nonneg x y))

omit [IsFiniteMeasure μ] in
theorem Green.ceiling {x : X} (h : Green μ G K) (hi : Integrable (fun y => G x y*f y) μ)
    (hM : 0 ≤ M) (hf : ∀ᵐ y ∂μ, f y ≤ M) : potential μ G f x ≤ K*M := by
  have hn := (h.row x).mul_const M
  refine (integral_mono_ae hi hn ?_).trans ?_
  · filter_upwards [hf] with y hy
    exact mul_le_mul_of_nonneg_left hy (h.nonneg _ _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h.total _) hM

theorem Green.joint (h : Green μ G K) (hf : Integrable f μ)
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    Integrable (Function.uncurry (fun x y => G x y * f y)) (μ.prod μ) := by
  have hi : Measurable (Function.uncurry (fun x y => G x y*f y)) :=
    h.meas.mul (hm.comp measurable_snd)
  apply (integrable_prod_iff' hi.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun y => ?_,?_⟩
  · simpa only [Function.uncurry,h.symm y] using (h.row y).mul_const (f y)
  have hsm := (hi.norm.stronglyMeasurable.integral_prod_left' (μ:=μ)).aestronglyMeasurable (μ:=μ)
  apply (hf.const_mul K).mono' hsm
  filter_upwards with y
  change ‖∫ x, ‖G x y * f y‖ ∂μ‖ ≤ K * f y
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h.nonneg _ y) (hn y))]
  have he : (∫ x, G x y * f y ∂μ) = (∫ x, G y x ∂μ) * f y := by
    rw [integral_mul_const]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => h.symm x y)
  rw [he,abs_of_nonneg (mul_nonneg (integral_nonneg (h.nonneg y)) (hn _))]
  exact mul_le_mul_of_nonneg_right (h.total y) (hn _)

theorem Green.mass (h : Green μ G K) (hf : Integrable f μ)
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    (∫ x, potential μ G f x ∂μ) ≤ K * ∫ x, f x ∂μ := by
  unfold potential
  have hi := h.joint hf hm hn
  rw [integral_integral_swap hi,← integral_const_mul]
  refine integral_mono hi.integral_prod_right (hf.const_mul K) ?_
  intro y
  change (∫ x, G x y * f y ∂μ) ≤ K * f y
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (hn _)
  exact (integral_congr_ae (μ:=μ) (f:=fun x => G x y) (g:=G y)
    (Eventually.of_forall fun x => h.symm x y)).le.trans (h.total y)

theorem Green.symmetric (h : Green μ G K) (hf : Box f M) (hg : Box g B) :
    (∫ x, f x * potential μ G g x ∂μ) = ∫ y, g y * potential μ G f y ∂μ := by
  have hi := h.joint (hg.integrable μ) hg.meas (fun x => (hg.val x).1)
  have hh : Integrable (Function.uncurry (fun x y => f x * (G x y * g y))) (μ.prod μ) :=
    hi.bdd_mul (hf.meas.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hf.norm z.1)
  unfold potential
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hh]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [h.symm x y]
  ring

#print axioms Green.mass
#print axioms Green.symmetric

end NonLocalLib.Application.E8Fifth
