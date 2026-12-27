module

public import NonLocalLib.Application.G8InteriorMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the local mass without losing powers of the smaller radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)

theorem ball_size [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (hr : 0 < r) :
    μ.real (ball x r) = r^dim * μ.real (ball 0 1) := by
  unfold Measure.real
  rw [Measure.addHaar_ball _ _ hr.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

def sliced (F : E → ℝ) (r : ℝ) (z y : E) := (ball z r).indicator (fun t => ‖F t‖) y

theorem slices (hf : Integrable F μ) (r : ℝ) (x : E) (R : ℝ) :
    Integrable (Function.uncurry (sliced F r)) ((μ.restrict (ball x R)).prod μ) := by
  have hh : MeasurableSet {p : E × E | dist p.2 p.1 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have : IsFiniteMeasure (μ.restrict (ball x R)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (hf.norm.comp_snd (μ.restrict (ball x R))).indicator hh

variable [Nontrivial E]

theorem slice_bound (F : E → ℝ) (x y : E) (hr : 0 < r) (hR : r ≤ R) :
    (∫ z in ball x R, sliced F r z y ∂μ) ≤
      (r^dim * vol₁) * (ball x (2*R)).indicator (fun t => ‖F t‖) y := by
  by_cases hy : y ∈ ball x (2*R)
  · rw [indicator_of_mem hy]
    have eq : (fun z => sliced F r z y) = (ball y r).indicator (fun _ : E => ‖F y‖) := by
      ext z
      simp [sliced,indicator,mem_ball,dist_comm y z]
    rw [eq,setIntegral_indicator measurableSet_ball]
    calc
      _ ≤ ∫ _ in ball y r, ‖F y‖ ∂μ :=
        setIntegral_mono_set (integrableOn_const measure_ball_lt_top.ne)
          (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => @inter_subset_right _ _ _ _)
      _ = _ := by rw [setIntegral_const,smul_eq_mul,ball_size μ y hr]
  rw [indicator_of_notMem hy,mul_zero]
  apply le_of_eq
  have hz' : (∫ _z in ball x R, (0:ℝ) ∂μ) = 0 := by simp
  refine Eq.trans ?_ hz'
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have h : y ∉ ball z r := fun ht => hy (mem_ball.mpr
    (by linarith [mem_ball.mp ht,mem_ball.mp hz,dist_triangle y z x]))
  exact indicator_of_notMem h _

theorem amount_integral (hf : Integrable F μ) (x : E) (hr : 0 < r) (hR : r ≤ R) :
    IntegrableOn (amount μ F r) (ball x R) μ ∧
    (∫ z in ball x R, amount μ F r z ∂μ) ≤ r^dim * vol₁ * amount μ F (2*R) x := by
  have hi := slices hf r x R
  have h : amount μ F r = fun z => ∫ y, sliced F r z y ∂μ := by
    ext z
    exact (integral_indicator measurableSet_ball).symm
  rw [h]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,amount,← integral_indicator measurableSet_ball,← integral_const_mul]
  exact integral_mono hi.integral_prod_right
    ((hf.norm.indicator measurableSet_ball).const_mul _) (fun y => slice_bound F x y hr hR)

end NonLocalLib.Application.G8.Interior
