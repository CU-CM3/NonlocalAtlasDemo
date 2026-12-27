module

public import NonLocalLib.Application.P10StateMass
public import NonLocalLib.Application.P10StateShortAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual two-scale kernel data and their moments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ} {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {Ω : Set (V d)}


/-- Positive even integrable profiles in the interaction balls, with a
measurable representative. Positivity at the center is immaterial. -/
structure Profile (d : ℕ) where
  ρ : Bond (volume : Measure (V d))
  r : ℝ
  pos : 0 < r
  nonneg : ∀ z, 0 ≤ ρ.g z
  near : ∀ᵐ z ∂volume, z ≠ 0 → ‖z‖ < r → 0 < ρ.g z
  support : ∀ z, r < ‖z‖ → ρ.g z = 0
  even : ∀ z, ρ.g (-z) = ρ.g z

/-- Periodic data of (4.1). Positivity on the compact cell gives the
uniform upper and lower bounds. -/
structure Medium (d : ℕ) (Y : Type*) [TopologicalSpace Y] where
  long : Profile d
  localBond : Profile d
  α : C(Y,ℝ)
  k : C(Y,ℝ)
  massDensity : C(Y,ℝ)
  β : C(Y × Y,ℝ)
  αpos : ∀ y, 0 < α y
  kpos : ∀ y, 0 < k y
  density_pos : ∀ y, 0 < massDensity y
  contrast_pos : ∀ y, 0 < β y
  symmetric : ∀ y z, β (y,z) = β (z,y)

namespace Profile
variable (D : Profile d)

def moment (w : V d → ℝ) (hm : Measurable w)
    {c : ℝ} (_hc : 0 ≤ c) (hw : ∀ z, ‖z‖ ≤ D.r → ‖w z‖ ≤ c) :
    Bond (volume : Measure (V d)) where
  g z := D.ρ.g z * w z
  meas := D.ρ.meas.mul hm
  finite := by
    apply (D.ρ.finite.norm.mul_const c).mono' (D.ρ.meas.mul hm).aestronglyMeasurable
    filter_upwards with z
    by_cases hz : ‖z‖ ≤ D.r
    · rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_left (hw z hz) (norm_nonneg _)
    simp [D.support z (not_le.mp hz)]

def quadratic := D.moment (fun z => ‖z‖ ^ 2) (measurable_id.norm.pow_const _)
  (sq_nonneg D.r) (fun z hz => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2)

def linear (i : Fin d) := D.moment (fun z => z i)
  (PiLp.continuous_apply 2 (fun _ => ℝ) i).measurable D.pos.le
  (fun z hz => (PiLp.norm_apply_le z i).trans hz)

def direction (i : Fin d) (z : V d) := z i / ‖z‖

theorem dir_le (i : Fin d) (z : V d) : ‖direction i z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [direction,hz]
  rw [direction,norm_div,Real.norm_of_nonneg (norm_nonneg _),div_le_iff₀ (norm_pos_iff.mpr hz),
    one_mul]
  exact PiLp.norm_apply_le z i

def tensor (i j : Fin d) := D.moment (fun z => direction i z * direction j z)
  (((PiLp.continuous_apply 2 (fun _ => ℝ) i).measurable.div measurable_id.norm).mul
    ((PiLp.continuous_apply 2 (fun _ => ℝ) j).measurable.div measurable_id.norm))
  zero_le_one (fun z _ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (dir_le j z)).trans (dir_le i z))

theorem quadratic_nonneg (z : V d) : 0 ≤ D.quadratic.g z :=
  mul_nonneg (D.nonneg z) (sq_nonneg _)

theorem weight_lower [NeZero d] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ω, a ≤ D.quadratic.weight Ω x := by
  apply D.quadratic.floor_exists ho hb D.quadratic_nonneg D.pos
  filter_upwards [D.near] with z hz
  exact fun h₁ h₂ => mul_pos (hz h₁ h₂) (sq_pos_of_pos (norm_pos_iff.mpr h₁))

theorem scale_linear (i : Fin d) {e : ℝ} (he : 0 < e) (z : V d) :
    e * ((D.linear i).dilate he).g z = (D.ρ.dilate he).g (-z) * z i := by
  simp only [linear,moment,Bond.dilate,smul_neg,D.even,PiLp.smul_apply,smul_eq_mul]
  field_simp

theorem scale_m {e : ℝ} (he : 0 < e) (z : V d) :
    e^2 * (D.quadratic.dilate he).g z = (D.ρ.dilate he).g z * ‖z‖^2 := by
  simp only [quadratic,moment,Bond.dilate,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
  field_simp

theorem scale_K (i j : Fin d) {e : ℝ} (he : 0 < e) (z : V d) :
    ((D.tensor i j).dilate he).g z = (D.ρ.dilate he).g z * (z i * z j / ‖z‖^2) := by
  have hd (k : Fin d) : direction k (e⁻¹ • z) = z k / ‖z‖ := by
    rw [direction,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),PiLp.smul_apply,
      smul_eq_mul,mul_div_mul_left _ _ (inv_ne_zero he.ne')]
  simp only [tensor,moment,Bond.dilate,hd,div_mul_div_comm,← sq,mul_assoc]

end Profile

namespace Medium
variable (D : Medium d Y)

def inverseDensity : C(Y,ℝ) :=
  ⟨fun y => (D.massDensity y)⁻¹,D.massDensity.continuous.inv₀ fun y => (D.density_pos y).ne'⟩

/-- The state terms use the reversed offset argument in the printed equation. -/
def backward : C(Y × Y,ℝ) :=
  ⟨fun z => D.β (z.1,z.1 + (z.1-z.2)),D.β.continuous.comp
    (continuous_fst.prodMk (continuous_fst.add (continuous_fst.sub continuous_snd)))⟩

end Medium

end NonLocalLib.Application.P10.Periodic.State
