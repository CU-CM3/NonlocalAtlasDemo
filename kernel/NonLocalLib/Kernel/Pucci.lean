module

public import NonLocalLib.Kernel.FractionalSymbol
public import NonLocalLib.Kernel.Increment
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation-invariant extremal operators with fractional weights

The parameters a,b multiply the positive and negative parts, respectively.
Putting the larger ellipticity constant first gives the upper operator.
-/

@[expose] public section
noncomputable section

open MeasureTheory Module Metric Set

namespace NonLocalLib.Kernel.Pucci

open Fractional Increment

def mix (a b t : ℝ) : ℝ := a * max t 0 - b * max (-t) 0

theorem mix_mul (a b t : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    mix a b (c * t) = c * mix a b t := by
  rw [mix, mix, ← mul_neg, show max (c * t) 0 = c * max t 0 by
    rw [mul_max_of_nonneg _ _ hc, mul_zero],
    show max (c * -t) 0 = c * max (-t) 0 by rw [mul_max_of_nonneg _ _ hc, mul_zero]]
  ring

theorem mix_max {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    mix b a t = max (a * t) (b * t) := by
  unfold mix
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht),
      max_eq_right (mul_le_mul_of_nonneg_right hab ht)]
    ring
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht),
      max_eq_left (mul_le_mul_of_nonpos_right hab ht)]
    ring

theorem mix_sub {a b : ℝ} (hab : a ≤ b) (t u : ℝ) :
    mix b a t - mix b a u ≤ mix b a (t-u) := by
  rw [mix_max hab, mix_max hab, mix_max hab, sub_le_iff_le_add]
  apply max_le
  · exact (show a*t = a*(t-u) + a*u by ring).trans_le
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (show b*t = b*(t-u) + b*u by ring).trans_le
      (add_le_add (le_max_right _ _) (le_max_right _ _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spatial dilation and positive amplitude normalization. -/
def zoom (r c : ℝ) (u : E → ℝ) (x : E) : ℝ := c * u (r • x)

/-- The sign is opposite to the positive fractional Laplacian. -/
def delta (u : E → ℝ) (x z : E) : ℝ := -second u z x

omit [InnerProductSpace ℝ E] in
theorem delta_eq (u : E → ℝ) (x z : E) :
    delta u x z = u (x+z) + u (x-z) - 2 * u x := by
  simp only [delta, second, diff, neg_add_cancel_right, sub_eq_add_neg]
  ring

theorem delta_zoom (r c : ℝ) (u : E → ℝ) (x z : E) :
    delta (zoom r c u) x z = c * delta u (r • x) (r • z) := by
  simp only [delta_eq, zoom, smul_add, smul_sub]
  ring

def integrand (a b σ : ℝ) (u : E → ℝ) (x z : E) : ℝ :=
  weight σ z * mix a b (delta u x z)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def extremal (a b σ : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  (2 - σ) * ∫ z, integrand a b σ u x z

variable {a b σ r c : ℝ} {u v : E → ℝ} {x : E}

/-- The maximal operator is subadditive at every point with convergent integrals. -/
theorem difference (hab : a ≤ b) (hs : σ ≤ 2)
    (hu : Integrable (integrand b a σ u x)) (hv : Integrable (integrand b a σ v x))
    (hd : Integrable (integrand b a σ (u-v) x)) :
    extremal b a σ u x - extremal b a σ v x ≤ extremal b a σ (u-v) x := by
  rw [extremal, extremal, extremal, ← mul_sub, ← integral_sub hu hv]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs)
  apply integral_mono (hu.sub hv) hd
  intro z
  have he : delta (u-v) x z = delta u x z - delta v x z := by
    simp only [delta_eq, Pi.sub_apply]
    ring
  rw [Pi.sub_apply, integrand, integrand, integrand, ← mul_sub, he]
  exact mul_le_mul_of_nonneg_left (mix_sub hab _ _) (weight_nonneg _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem integrand_zoom (hr : 0 < r) (hc : 0 ≤ c) (a b σ : ℝ) (u : E → ℝ) (x z : E) :
    integrand a b σ (zoom r c u) x z = (r ^ finrank ℝ E * r ^ σ * c) *
      integrand a b σ u (r • x) (r • z) := by
  simp only [integrand, delta_zoom, mix_mul _ _ _ hc, weight, norm_smul,
    Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)]
  rw [show -(finrank ℝ E : ℝ) - σ = -((finrank ℝ E : ℝ) + σ) by ring,
    Real.rpow_neg hr.le, Real.rpow_add hr, Real.rpow_natCast]
  field_simp

theorem integrable_zoom (hr : 0 < r) (hc : 0 ≤ c)
    (h : Integrable (integrand a b σ u (r • x))) :
    Integrable (integrand a b σ (zoom r c u) x) := by
  have hh := (integrable_comp_smul_iff volume _ hr.ne').mpr h
  exact (hh.const_mul (r ^ finrank ℝ E * r ^ σ * c)).congr
    (ae_of_all _ fun z => (integrand_zoom hr hc a b σ u x z).symm)

theorem extremal_zoom (hr : 0 < r) (hc : 0 ≤ c) (a b σ : ℝ) (u : E → ℝ) (x : E) :
    extremal a b σ (zoom r c u) x = (r ^ σ * c) * extremal a b σ u (r • x) := by
  unfold extremal
  simp_rw [integrand_zoom hr hc]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ r (hR := hr.le),
    smul_eq_mul]
  field_simp

/-- Classical supersolution inequalities for a fixed radius, with convergence
required at every tested point. -/
def Super (a b σ C r : ℝ) (u : E → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ ∀ x ∈ ball 0 (2*r),
    Integrable (integrand a b σ u x) ∧ extremal a b σ u x ≤ C

theorem Super.zoom_unit {C θ : ℝ} (h : Super a b σ C r u) (hr : 0 < r)
    (hc : 0 ≤ c) (hsmall : r ^ σ * c * C ≤ θ) :
    Super a b σ θ 1 (zoom r c u) := by
  refine ⟨fun x => mul_nonneg hc (h.1 _), ?_⟩
  intro x hx
  have hx' : r • x ∈ ball (0:E) (2*r) := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
    rw [mem_ball, dist_zero_right, mul_one] at hx
    exact mul_lt_mul_of_pos_right hx hr
  obtain ⟨hi, hl⟩ := h.2 _ hx'
  refine ⟨integrable_zoom hr hc hi, ?_⟩
  rw [extremal_zoom hr hc]
  exact (mul_le_mul_of_nonneg_left hl
    (mul_nonneg (Real.rpow_nonneg hr.le _) hc)).trans hsmall

end NonLocalLib.Kernel.Pucci
