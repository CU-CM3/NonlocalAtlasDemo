module

public import NonLocalLib.Application.S12InterpolationErrorField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Transfer of coefficient error to the physical L² norm

The interior zero-extension convention is only used for
the coefficient difference. The actual solution error is
integrated on Ω. The comparison also proves integrability,
excluding the zero value assigned to undefined integrals.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

theorem box_nonneg (ι : Type*) [Fintype ι] (R H₀ : ℝ) :
    0 ≤ boxConstant ι R H₀ := Real.sqrt_nonneg _

omit [DecidableEq ι] in
theorem grid_nonneg (h : ι → ℝ) (Ω : Set (ι → ℝ)) (U : Displacement ι) :
    0 ≤ gridNorm h Ω U := Real.sqrt_nonneg _

theorem field_measurable (h : ι → ℝ) (d : ∀ j, Jet (U j) B) (V : Displacement ι) :
    Measurable (errorDensity h U V) := by
  apply Finset.measurable_sum
  exact fun i _ => ((d i).smooth.continuous.measurable.sub (RK_measurable h (V i))).pow_const 2

theorem displacement_control (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (ho : MeasurableSet Ω)
    (z : InteriorArray h Ω (U-V)) (d : ∀ j, Jet (U j) B)
    (b : ∀ j, Order2 (U j) M) (hm : 0 ≤ M) :
    IntegrableOn (errorDensity h U V) Ω ∧
    solutionError h Ω U V ≤
      2*(boxConstant ι R H₀*(C0 ι*M*Hmax^2) + gridNorm h Ω (U-V)) := by
  let A := Metric.closedBall (0 : ι → ℝ) (R+2*H₀)
  let C := C0 ι*M*Hmax^2
  let f := A.indicator (fun _ => dim ι*C^2)
  let g := squaredField h Ω (U-V)
  have ha : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hd := dim_nonneg ι
  have fi : Integrable f :=
    (integrableOn_const (measure_closedBall_lt_top.ne : volume A ≠ ⊤)).integrable_indicator ha
  have gi : Integrable g := array_integrable m le hp bounded z
  have r : Integrable (fun x => 2*f x + 2*g x) :=
    (fi.const_mul 2).add (gi.const_mul 2)
  have p (x : ι → ℝ) : 0 ≤ Ω.indicator (errorDensity h U V) x :=
    indicator_nonneg (fun y _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have bound (x : ι → ℝ) : Ω.indicator (errorDensity h U V) x ≤ 2*f x + 2*g x := by
    by_cases hx : x ∈ Ω
    · have hx' : x ∈ A := by
        change x ∈ Metric.closedBall (0 : ι → ℝ) (R+2*H₀)
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (bounded x hx).trans (le_add_of_nonneg_right (by positivity))
      rw [indicator_of_mem hx,show f x = _ from indicator_of_mem hx' _]
      exact field_control m z d b hm x
    rw [indicator_of_notMem hx]
    have fg : 0 ≤ f x := indicator_nonneg (fun _ _ => by positivity) _
    have gg : 0 ≤ g x := grid_density_nonneg _ _ _ _
    positivity
  have ei : Integrable (Ω.indicator (errorDensity h U V)) := by
    apply r.mono' ((field_measurable h d V).indicator ho).aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (p x)];exact bound x
  refine ⟨(integrable_indicator_iff ho).mp ei,?_⟩
  have ec : (∫ x, f x) = (boxConstant ι R H₀*C)^2 := by
    unfold f boxConstant
    rw [integral_indicator ha,setIntegral_const,smul_eq_mul,mul_pow (Real.sqrt _) C,
      Real.sq_sqrt (mul_nonneg measureReal_nonneg hd)]
    change volume.real A * (dim ι*C^2) = volume.real A * dim ι * C^2
    ring
  have eg : (∫ x, g x) = gridNorm h Ω (U-V)^2 :=
    (Real.sq_sqrt (integral_nonneg (grid_density_nonneg h Ω (U-V)))).symm
  have hc : 0 ≤ C := by unfold C;have t := C0_nonneg ι; positivity
  have hb := mul_nonneg (box_nonneg ι R H₀) hc
  have hg := grid_nonneg h Ω (U-V)
  unfold solutionError
  rw [← integral_indicator ho]
  refine (Real.sqrt_le_sqrt (integral_mono ei r bound)).trans ?_
  rw [integral_add (fi.const_mul 2) (gi.const_mul 2),integral_const_mul,
      integral_const_mul,ec,eg]
  refine (Real.sqrt_le_sqrt (show _ ≤
      (2*(boxConstant ι R H₀*C + gridNorm h Ω (U-V)))^2 from ?_)).trans_eq (Real.sqrt_sq
        (by positivity))
  nlinarith only [sq_nonneg (boxConstant ι R H₀*C),sq_nonneg (gridNorm h Ω (U-V)),
    mul_nonneg hb hg]

#print axioms displacement_control

end NonLocalLib.Application.S12.Interpolation
