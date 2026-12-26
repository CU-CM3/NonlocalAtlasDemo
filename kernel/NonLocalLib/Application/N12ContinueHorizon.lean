module

public import NonLocalLib.Application.N12ContinueAlgebra
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N12 · Analytical area from the actual two-dimensional horizon

Seleson, Du and Parks, SAND2016-7606J (25 July 2016), equations
(23), (41)–(42), (46)–(49) and (56)–(60). We evaluate the volume
integral before solving for the two classes of quadrature areas.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Horizon

open NonLocalLib.Application.N12Algebra Real MeasureTheory Set Metric

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def moment (α δ : ℝ) :=
  ∫ x in ball (0:Plane) δ, Weights.influence α ‖x‖ * ‖x‖^2

theorem radial {r : ℝ} (hr : 0 < r) (α : ℝ) :
    r * (Weights.influence α r * r^2) = r^(3-α) := by
  rw [Weights.influence, Real.rpow_sub hr]
  norm_num
  ring

theorem area : volume.real (ball (0:Plane) 1) = π := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp [pi_nonneg]

theorem finite {α δ : ℝ} (ha : α < 4) (hd : 0 < δ) :
    IntegrableOn (fun x : Plane => Weights.influence α ‖x‖ * ‖x‖^2)
      (ball (0:Plane) δ) := by
  rw [integrableOn_fun_norm_addHaar (volume : Measure Plane)
    (f := fun r => Weights.influence α r * r^2)]
  have hx : IntegrableOn (fun r : ℝ => r^(3-α)) (Ioc 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  apply (integrableOn_congr_fun _ measurableSet_Ioo).mpr
    (hx.mono_set Ioo_subset_Ioc_self)
  intro r hr
  simp only [show Module.finrank ℝ Plane = 2 by simp [Plane], Nat.reduceSub,
    pow_one, smul_eq_mul]
  exact radial hr.1 α

theorem computed {α δ : ℝ} (ha : α < 4) (hd : 0 < δ) :
    moment α δ = Weights.volume α δ := by
  let w := fun r : ℝ => Weights.influence α r * r^2
  have h := integral_fun_norm_addHaar (volume : Measure Plane) ((Iio δ).indicator w)
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane], nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, area] at h
  have s : moment α δ = ∫ x : Plane, (Iio δ).indicator w ‖x‖ := by
    rw [moment, ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    simp [w,indicator]
  rw [s,h]
  have e : (∫ r in Ioi (0:ℝ), r^(2-1:ℕ) • ((Iio δ).indicator w r)) =
      ∫ r in Ioo (0:ℝ) δ, r^(3-α) := by
    conv_rhs =>
      rw [← inter_eq_self_of_subset_right (show Ioo 0 δ ⊆ Ioi (0:ℝ) from Ioo_subset_Ioi_self),
        ← setIntegral_indicator measurableSet_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change r^(2-1:ℕ) • ((Iio δ).indicator w r) = _
    by_cases h₂ : r < δ
    · rw [indicator_of_mem (show r ∈ Iio δ from h₂),
        indicator_of_mem (show r ∈ Ioo 0 δ from ⟨hr,h₂⟩)]
      exact (show r^(2-1:ℕ) • w r = _ by
        rw [show 2-1 = (1:ℕ) by decide,pow_one,smul_eq_mul]; exact radial hr α)
    · rw [indicator_of_notMem (show r ∉ Iio δ from h₂),
        indicator_of_notMem (show r ∉ Ioo 0 δ from fun k => h₂ k.2), smul_zero]
  rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
    integral_rpow (Or.inl (by linarith)), show 3-α+1 = 4-α by ring,
    zero_rpow (by linarith), Weights.volume]
  norm_num
  ring

def axial (α δ h : ℝ) := moment α δ / (8*Weights.influence α h*h^2)
def diagonal (α δ h : ℝ) := moment α δ / (16*Weights.influence α (√2*h)*h^2)

def conditions (α δ h L D : ℝ) :=
  let A := 4*h^2 / moment α δ * Weights.influence α h * L
  let B := 4*h^2 / moment α δ * (2 * Weights.influence α (√2*h)) * D
  A+B = 1 ∧ 2*B = 1 ∧ 2*A-(A+B)^2 = 0 ∧ 2*B-(A+B)^2 = 0

theorem conditions_iff {h δ α : ℝ} (hh : 0 < h) (hd : 0 < δ) (ha : α < 4)
    (L D : ℝ) :
    conditions α δ h L D ↔ L = axial α δ h ∧ D = diagonal α δ h := by
  have h0 : 0 < 4-α := by linarith
  have hm : 0 < Weights.volume α δ := by unfold Weights.volume; positivity
  have hp : 0 < Weights.influence α h := by unfold Weights.influence; positivity
  have hq : 0 < Weights.influence α (√2*h) := by unfold Weights.influence; positivity
  have hw := half_weights hh hd ha
  dsimp only at hw
  unfold conditions axial diagonal
  rw [computed ha hd]
  change _ ↔ L = Weights.axial α δ h ∧ D = Weights.diagonal α δ h
  constructor
  · rintro ⟨h₁,h₂,_⟩
    constructor
    · apply mul_left_cancel₀ (show 4*h^2 / Weights.volume α δ * Weights.influence α h ≠ 0 by positivity)
      linarith only [h₁,h₂, hw.1]
    · apply mul_left_cancel₀
        (show 4*h^2 / Weights.volume α δ * (2*Weights.influence α (√2*h)) ≠ 0 by positivity)
      linarith only [h₂, hw.2]
  · rintro ⟨rfl,rfl⟩
    dsimp only
    rw [hw.1,hw.2]
    norm_num

-- claim: N12-result-4@2
/-- Table 1, p. 17. Compute the two-dimensional weighted volume, solve
the four moment conditions uniquely and derive the area ratio. At α = 2
and δ = h all eight entries are equal, including their common magnitude. -/
theorem table {h δ α : ℝ} (hh : 0 < h) (hd : 0 < δ) (ha : α < 4) :
    moment α δ = 2 * π * δ^(4-α)/(4-α) ∧
    (∀ L D, conditions α δ h L D ↔ L = axial α δ h ∧ D = diagonal α δ h) ∧
    0 < axial α δ h ∧ 0 < diagonal α δ h ∧
    axial α δ h = 2 ^ (1-α/2) * diagonal α δ h ∧
    (α = 2 → δ = h → axial α δ h = π*h^2/8 ∧ diagonal α δ h = π*h^2/8) := by
  refine ⟨computed ha hd, conditions_iff hh hd ha,?_⟩
  unfold axial diagonal
  rw [computed ha hd]
  exact Weights.analytical_rule hh hd ha

#print axioms finite
#print axioms table

end NonLocalLib.Application.N12.Horizon
