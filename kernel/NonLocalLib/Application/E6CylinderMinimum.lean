module

public import NonLocalLib.Application.E6CylinderGraph
public import NonLocalLib.Application.E6TraceStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence for the cylinder functional with a continuous trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open E1Best E6Functional E6StepMoment NonLocalLib.Kernel.ImplicitFlow

variable {X H : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m h B : ℝ} {g : X → ℝ}

def response (T : H →L[ℝ] Lp ℝ 2 ν) (m : ℝ) (U : H) : X → ℝ :=
  fun x => pressure m⁻¹ (T U x)

theorem response_meas (T : H →L[ℝ] Lp ℝ 2 ν) (m : ℝ) (U : H) :
    Measurable (response T m U) := by
  have hx := (Lp.stronglyMeasurable (T U)).measurable
  unfold response pressure
  fun_prop

theorem invert (hm : 0 < m) (x : ℝ) : pressure m (pressure m⁻¹ x) = x := by
  rw [E6Dissipation.iterate_power (inv_pos.mpr hm) hm,inv_mul_cancel₀ hm.ne',E6Mild.identity]

theorem response_int [IsFiniteMeasure ν] (T : H →L[ℝ] Lp ℝ 2 ν) (U : H)
    (hm : 0 < m) (hi : Integrable (fun x => |T U x|^(1 + m⁻¹)) ν) :
    Integrable (response T m U) ν := by
  refine ((integrable_const (1:ℝ)).add hi).mono'
    (response_meas T m U).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  simp only [response,Real.norm_eq_abs,magnitude (inv_pos.mpr hm),Pi.add_apply]
  rcases le_total |T U x| 1 with h|h
  · exact (Real.rpow_le_one (abs_nonneg _) h (inv_pos.mpr hm).le).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  exact (Real.rpow_le_rpow_of_exponent_le h (show m⁻¹ ≤ 1 + m⁻¹ by linarith)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- Euler equation for every direction whose trace belongs to the power domain. -/
theorem minimize [CompleteSpace H] [IsFiniteMeasure ν]
    (T : H →L[ℝ] Lp ℝ 2 ν) (hm : 0 < m) (hh : 0 < h)
    (hg : Integrable g ν) (hb : Cap ν g B) :
    ∃ U, Integrable (response T m U) ν ∧
      ∀ W, MemLp (⇑(T W)) (ENNReal.ofReal (1 + m⁻¹)) ν →
        (∫ x, response T m U x * T W x ∂ν) - (∫ x, g x * T W x ∂ν) = -⟪h • U,W⟫ := by
  let p := 1 + m⁻¹
  let q := ENNReal.ofReal p
  have hp' : 1 < p := lt_add_of_pos_right _ (inv_pos.mpr hm)
  have hp : Power p q := ⟨hp',ENNReal.toReal_ofReal (zero_lt_one.trans hp').le⟩
  let _ : Fact (1 ≤ q) :=
    ⟨by simpa only [q,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp'.le⟩
  obtain ⟨L,hL⟩ := source hp hg hb
  let D := graph T q
  obtain ⟨A,hA,hmin⟩ := E6Minimize.minimize (S := (D : Set (Pair ν q H))) hp hh L
    ⟨_,D.zero_mem⟩ (fun _ hu _ hv => D.smul_mem _ (D.add_mem hu hv)) graph_closed
  have he : ⇑A.1 =ᵐ[ν] ⇑(T A.2) := hA
  refine ⟨A.2,response_int T A.2 hm ((hp.int A.1).congr
    (he.fun_comp (fun z => |z|^p))),?_⟩
  intro W hw
  have eq := stationary (T := T) hp (A := A) hA hmin (W := W) hw.coeFn_toLp
  rw [show p-1=m⁻¹ by unfold p; ring,hL] at eq
  refine Eq.trans ?_ eq
  congr 1
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [response,hx]
  · apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx]

end NonLocalLib.Application.E6Cylinder
