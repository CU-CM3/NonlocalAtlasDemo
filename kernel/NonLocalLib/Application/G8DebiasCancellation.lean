module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Group.Integral

/-!
# G8 · Exact kernel law for density-corrected samples
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {f : Vec d → ℝ} {b B h δ : ℝ} {S : Set (Vec d)} {η : ℝ → ℝ}

theorem scaled_kernel (R : Radial η B) (hh : 0 < h) (x : Vec d) (q : Vec d → ℝ) :
    (∫ y, η ‖delta h x y‖ * q (delta h x y)) = h^d * ∫ z, q z ∂κ d η := by
  let g := fun z : Vec d => η ‖z‖ * q z
  have he := integral_sub_right_eq_self (μ:=volume) (fun v => g (h⁻¹ • v)) x
  have hd := Measure.integral_comp_inv_smul_of_nonneg volume g hh.le
  simp only [smul_eq_mul,Vec,finrank_euclideanSpace,Fintype.card_fin] at hd
  change (∫ y, g (h⁻¹ • (y-x))) = _
  rw [he,hd,integral_kernel R,← integral_indicator measurableSet_ball]
  apply congrArg (fun t : ℝ => h^d*t)
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ ball (0:Vec d) 2
  · rw [indicator_of_mem hz]
  have hu : 2 ≤ ‖z‖ := le_of_not_gt (by simpa using hz)
  rw [indicator_of_notMem hz]
  simp [g,R.cutoff _ hu]

def mask (S : Set (Vec d)) (x : Vec d) : ℝ := if x ∈ S then 1 else 0

theorem cancellation (H : Patch f S b h) (hh : 0 < h) (R : Radial η B)
    (x : Vec d) (q : Vec d → ℝ) :
    (∫ y, importance η h f S x y * q (delta h x y) ∂law f) =
      h^d * ∫ z, q z * mask S x ∂κ d η := by
  by_cases hx : x ∈ S
  · simp only [mask,ite_eq_left hx,mul_one]
    rw [← scaled_kernel R hh x,law,integral_withDensity_eq_integral_toReal_smul
      H.meas.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards with y
    rw [importance,ite_eq_left hx,smul_eq_mul]
    by_cases ha : η ‖delta h x y‖ = 0
    · simp [ha]
    have hp := lt_of_lt_of_le H.pos (active H hh R hx ha).2
    rw [ENNReal.toReal_ofReal hp.le]
    field_simp
  simp [importance,mask,hx]

end NonLocalLib.Application.G8.Debias
