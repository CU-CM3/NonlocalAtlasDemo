module

public import NonLocalLib.Kernel.Softening
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of a history-dependent bond force

A deformed bond is already divided by its reference length. The
direction is defined to be zero at collapse. Its discontinuity is
cancelled by the vanishing of the scalar force at stretch −1.
-/

@[expose] public section

noncomputable section

namespace NonLocalLib.Kernel.BondHistory

open Softening

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ M : ℝ} {u v : ι → E → E}

def axis (x : E) : E := ‖x‖⁻¹ • x

theorem axis_unit_of_ne {x : E} (hx : x ≠ 0) : ‖axis x‖ = 1 := by
  rw [axis, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem axis_unit (x : E) : ‖axis x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [axis, hx]
  · exact (axis_unit_of_ne hx).le

theorem axis_cancel (x : E) : ‖x‖ • axis x = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [axis, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem axis_change (x y : E) : ‖y‖ * ‖axis x - axis y‖ ≤ 2 * ‖x - y‖ := by
  have h : ‖y‖ • (axis x - axis y) = (‖y‖ - ‖x‖) • axis x + (x - y) := by
    rw [smul_sub, sub_smul, axis_cancel, axis_cancel]
    abel
  rw [← Real.norm_of_nonneg (norm_nonneg y), ← norm_smul, h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, two_mul]
  have hn := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at hn
  exact add_le_add_left ((mul_le_of_le_one_right (abs_nonneg _) (axis_unit x)).trans hn) _

def stretch (x : E) : ℝ := ‖x‖ - 1

omit [NormedSpace ℝ E] in
theorem stretch_change (x y : E) : |stretch x - stretch y| ≤ ‖x - y‖ := by
  rw [stretch, stretch, sub_sub_sub_cancel_right]
  exact abs_norm_sub_norm_le _ _

def radial (s : Thresholds) (x : E) : E := s.force (stretch x) • axis x

theorem radial_bound (s : Thresholds) (x : E) : ‖radial s x‖ ≤ s.bound := by
  rw [radial, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (axis_unit x)).trans (s.force_bound _)

theorem radial_change (s : Thresholds) (x y : E) :
    ‖radial s x - radial s y‖ ≤ 3 * s.slope * ‖x - y‖ := by
  have hx : |s.force (stretch x) - s.force (stretch y)| ≤ s.slope * ‖x - y‖ :=
    (s.force_change _ _).trans
      (mul_le_mul_of_nonneg_left (stretch_change x y) s.slope_pos.le)
  have hy : |s.force (stretch y)| ≤ s.slope * ‖y‖ := by
    have hh := s.force_change (stretch y) (-1)
    rw [s.force_below s.floor.le, sub_zero, stretch, sub_neg_eq_add, sub_add_cancel,
      abs_of_nonneg (norm_nonneg _)] at hh
    exact hh
  rw [show radial s x - radial s y =
    (s.force (stretch x) - s.force (stretch y)) • axis x +
      s.force (stretch y) • (axis x - axis y) by
    rw [radial, radial, sub_smul, smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg _) (axis_unit x)).trans hx
  have h₂ := mul_le_mul_of_nonneg_right hy (norm_nonneg (axis x - axis y))
  rw [mul_assoc] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (axis_change x y) s.slope_pos.le)
  linarith

/-- Historical peak over an arbitrary index set, including a time interval. -/
def peak (x : ι → E) : ℝ := ⨆ i, stretch (x i)

omit [NormedSpace ℝ E] in
theorem peak_le [Nonempty ι] {x y : ι → E}
    (hy : BddAbove (Set.range fun i => stretch (y i)))
    (hd : ∀ i, ‖x i - y i‖ ≤ δ) : peak x ≤ peak y + δ := by
  apply ciSup_le
  intro i
  have h := (le_abs_self _).trans ((stretch_change _ _).trans (hd i))
  have h' : stretch (y i) ≤ peak y := le_ciSup hy i
  linarith

omit [NormedSpace ℝ E] in
theorem peak_change [Nonempty ι] {x y : ι → E}
    (hx : BddAbove (Set.range fun i => stretch (x i)))
    (hy : BddAbove (Set.range fun i => stretch (y i)))
    (hd : ∀ i, ‖x i - y i‖ ≤ δ) : |peak x - peak y| ≤ δ := by
  have h := peak_le hy hd
  have h' := peak_le (x := y) hx (δ := δ) (fun i => by rw [norm_sub_rev]; exact hd i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def damaged (s : Thresholds) (t : ι) (x : ι → E) : E :=
  s.damage (peak x) • radial s (x t)

def sensitivity (s : Thresholds) : ℝ := 3 * s.slope + s.bound * s.loss

theorem sensitivity_pos (s : Thresholds) : 0 < sensitivity s :=
  add_pos (mul_pos (by norm_num) s.slope_pos) (mul_pos s.bound_pos s.loss_pos)

theorem damaged_change (s : Thresholds) (t : ι) {x y : ι → E}
    (hx : BddAbove (Set.range fun i => stretch (x i)))
    (hy : BddAbove (Set.range fun i => stretch (y i)))
    (hd : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖damaged s t x - damaged s t y‖ ≤ sensitivity s * δ := by
  let _ : Nonempty ι := ⟨t⟩
  have hδ := (norm_nonneg _).trans (hd t)
  have hd' := (s.damage_change (peak x) (peak y)).trans
    (mul_le_mul_of_nonneg_left (peak_change hx hy hd) s.loss_pos.le)
  rw [show damaged s t x - damaged s t y =
    s.damage (peak x) • (radial s (x t) - radial s (y t)) +
    (s.damage (peak x) - s.damage (peak y)) • radial s (y t) by
    rw [damaged, damaged, sub_smul, smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (s.damage_bounds _).1]
  have h₁ := (mul_le_of_le_one_left (norm_nonneg _) (s.damage_bounds (peak x)).2).trans
    ((radial_change s (x t) (y t)).trans
      (mul_le_mul_of_nonneg_left (hd t) (mul_nonneg (by norm_num) s.slope_pos.le)))
  have h₂ := mul_le_mul hd' (radial_bound s (y t)) (norm_nonneg _) (mul_nonneg s.loss_pos.le hδ)
  unfold sensitivity
  linarith

/-- Physical deformed bond divided by the reference length. At a
self-interaction the convention gives a zero contribution. -/
def bond (u : ι → E → E) (x y : E) (t : ι) : E :=
  ‖y - x‖⁻¹ • (u t y - u t x + (y - x))

theorem bond_change (hd : ∀ i x, ‖u i x - v i x‖ ≤ δ) (x y : E) (i : ι) :
    ‖bond u x y i - bond v x y i‖ ≤ ‖y - x‖⁻¹ * (2 * δ) := by
  rw [bond, bond, ← smul_sub, add_sub_add_right_eq_sub, sub_sub_sub_comm, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖y - x‖⁻¹), two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hd i y) (hd i x)))
    (by positivity)

theorem bounded_peak (hu : ∀ i x, ‖u i x‖ ≤ M) (x y : E) :
    BddAbove (Set.range fun i => stretch (bond u x y i)) := by
  refine ⟨‖y - x‖⁻¹ * (M + M + ‖y - x‖) - 1, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only [stretch, bond]
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖y - x‖⁻¹)]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans (add_le_add (hu i y) (hu i x))) _)) (by positivity)) _

theorem damaged_zero (s : Thresholds) (t : ι) (x y : E) :
    damaged s t (bond 0 x y) = 0 := by
  have h : bond (0 : ι → E → E) x y t = axis (y - x) := by simp [bond, axis]
  rw [damaged, radial, h]
  by_cases hy : y - x = 0
  · simp [hy, axis]
  · rw [stretch, axis_unit_of_ne hy, sub_self, s.force_zero, zero_smul, smul_zero]

section Measured

open MeasureTheory

variable [MeasurableSpace E] {μ : Measure E} {k : E → E → ℝ} {N A : ℝ}

def weight (k : E → E → ℝ) (x y : E) := |k x y| * ‖y - x‖⁻¹

def density (k : E → E → ℝ) (s : Thresholds) (t : ι)
    (u : ι → E → E) (x y : E) := k x y • damaged s t (bond u x y)

def internal (μ : Measure E) (k : E → E → ℝ) (s : Thresholds) (t : ι)
    (u : ι → E → E) (x : E) := ∫ y, density k s t u x y ∂μ

omit [MeasurableSpace E] in
theorem density_gap (k : E → E → ℝ) (s : Thresholds) (t : ι)
    (hu : ∀ i x, ‖u i x‖ ≤ M) (hv : ∀ i x, ‖v i x‖ ≤ N)
    (hd : ∀ i x, ‖u i x - v i x‖ ≤ δ) (x y : E) :
    ‖density k s t u x y - density k s t v x y‖ ≤
      weight k x y * (2 * sensitivity s * δ) := by
  rw [density, density, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have h := damaged_change s t (bounded_peak hu x y) (bounded_peak hv x y)
    (bond_change hd x y)
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
  unfold weight
  ring

theorem density_integrable (s : Thresholds) (t : ι) {x : E}
    (hw : Integrable (weight k x) μ) (hu : ∀ i z, ‖u i z‖ ≤ M)
    (hmeas : AEStronglyMeasurable (density k s t u x) μ) :
    Integrable (density k s t u x) μ := by
  apply (hw.mul_const (2 * sensitivity s * M)).mono' hmeas
  filter_upwards with y
  have h0 : ∀ i z, ‖(0 : ι → E → E) i z‖ ≤ (0 : ℝ) := by simp
  have h := density_gap k s t hu h0 (δ := M)
    (fun i z => by simpa using hu i z) x y
  have hz : density k s t (0 : ι → E → E) x y = 0 := by simp [density, damaged_zero]
  rwa [hz, sub_zero] at h

/-- One row of the field. The sole kernel integral is the inverse-length
moment. The pointwise history bound is imposed before taking the peak. -/
theorem internal_change (s : Thresholds) (t : ι) {x : E}
    (hw : Integrable (weight k x) μ) (ha : (∫ y, weight k x y ∂μ) ≤ A)
    (hu : ∀ i z, ‖u i z‖ ≤ M) (hv : ∀ i z, ‖v i z‖ ≤ N)
    (hd : ∀ i z, ‖u i z - v i z‖ ≤ δ)
    (hmu : AEStronglyMeasurable (density k s t u x) μ)
    (hmv : AEStronglyMeasurable (density k s t v x) μ) :
    ‖internal μ k s t u x - internal μ k s t v x‖ ≤ 2 * A * sensitivity s * δ := by
  have hi := density_integrable s t hw hu hmu
  have hj := density_integrable s t hw hv hmv
  have hδ := (norm_nonneg _).trans (hd t x)
  have hpos := sensitivity_pos s
  rw [internal, internal, ← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hi.sub hj).norm (hw.mul_const (2 * sensitivity s * δ))
    (density_gap k s t hu hv hd x)).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (by ring)

theorem internal_growth (s : Thresholds) (t : ι) {x : E}
    (hw : Integrable (weight k x) μ) (ha : (∫ y, weight k x y ∂μ) ≤ A)
    (hu : ∀ i z, ‖u i z‖ ≤ M)
    (hmu : AEStronglyMeasurable (density k s t u x) μ) :
    ‖internal μ k s t u x‖ ≤ 2 * A * sensitivity s * M := by
  have h0 : ∀ i z, ‖(0 : ι → E → E) i z‖ ≤ (0 : ℝ) := by simp
  have hz : density k s t (0 : ι → E → E) x = 0 := by
    funext y
    simp [density, damaged_zero]
  have hm : AEStronglyMeasurable (density k s t (0 : ι → E → E) x) μ := by
    rw [hz]
    exact aestronglyMeasurable_const
  have h := internal_change s t hw ha hu h0 (δ := M)
    (fun i z => by simpa using hu i z) hmu hm
  have hz' : internal μ k s t (0 : ι → E → E) x = 0 := by simp [internal, hz]
  rwa [hz', sub_zero] at h

end Measured

end NonLocalLib.Kernel.BondHistory
