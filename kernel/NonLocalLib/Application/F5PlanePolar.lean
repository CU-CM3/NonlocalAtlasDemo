module

public import NonLocalLib.Application.F5PlaneOperator
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrable radial weights at both ends
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)


variable [Nontrivial H]

theorem radial_exp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H] (s b : ℝ) (hr : 0 < r) :
    r^(Module.finrank ℝ H - 1) * (r^b * r^exponent H s) = r^(b-2-s) := by
  rw [← Real.rpow_natCast,← Real.rpow_add hr,← Real.rpow_add hr,
    Nat.cast_sub (Module.finrank_pos (R:=ℝ) (M:=H))]
  unfold exponent
  congr 1
  push_cast
  ring

theorem moment (hb : b < 1+s) (ht : 0 < t) :
    Integrable (fun z : H => ‖z‖^b * weight s t z) vol := by
  let u (r : ℝ) := r^b * (if t ≤ r then r^exponent H s else (0:ℝ))
  change Integrable (fun z : H => u ‖z‖) vol
  rw [integrable_fun_norm_addHaar]
  have hi : IntegrableOn (fun r : ℝ => r^(b-2-s)) (Ici t) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) ht
  apply (hi.integrable_indicator measurableSet_Ici).integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  by_cases h : t ≤ r
  · simp only [indicator_of_mem (show r ∈ Ici t from h),u,ite_eq_left h,smul_eq_mul]
    exact (radial_exp H s b hr).symm
  simp [u,h]

theorem integrable_weight (hs : 0 < s) (ht : 0 < t) : Integrable (weight (H:=H) s t) vol := by
  simpa only [Real.rpow_zero,one_mul] using
    (moment (H:=H) (by linarith : (0:ℝ) < 1+s) ht)

theorem integrable_gauge (hs : 0 < s) (ha : α < s) (ht : 0 < t) :
    Integrable (fun z : H => gauge α z * weight s t z) vol := by
  simp only [gauge,add_mul,one_mul]
  exact (integrable_weight hs ht).add (moment (by linarith : 1+α < 1+s) ht)

def localCost (s r : ℝ) (z : H) :=
  if ‖z‖ < r then ‖z‖^2 * ‖z‖^exponent H s else (0:ℝ)

omit [FiniteDimensional ℝ H] [BorelSpace H] [MeasurableSpace H] [Nontrivial H] in
theorem localCost_nonneg (s r : ℝ) (z : H) : 0 ≤ localCost s r z := by
  unfold localCost; split <;> positivity

theorem local_int (hs : s < 1) (hr : 0 < r) :
    Integrable (localCost (H:=H) s r) vol := by
  let u (y : ℝ) := if y < r then y^2*y^exponent H s else (0:ℝ)
  change Integrable (fun z : H => u ‖z‖) vol
  rw [integrable_fun_norm_addHaar]
  have hi : IntegrableOn (fun y : ℝ => y^((2:ℝ)-2-s)) (Ioo 0 r) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr (by linarith)
  apply (hi.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun _ measurableSet_Ioi
  intro y hy
  change 0 < y at hy
  by_cases h : y < r
  · simp only [indicator_of_mem (show y ∈ Ioo 0 r from ⟨hy,h⟩),u,ite_eq_left h,smul_eq_mul]
    simpa only [Real.rpow_two] using (radial_exp H s 2 hy).symm
  simp [u,h]

end NonLocalLib.Application.F5.Planar
