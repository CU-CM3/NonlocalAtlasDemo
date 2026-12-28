module

public import NonLocalLib.Kernel.FourthMoments
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · The scalar component of a quadratic probe

Section 5, before Proposition 5.1. The hat profile has integral one,
whereas Isotropic.Profile normalizes the second moment to the dimension.
This computes the positive integral operator for zero perturbation,
at a point translated to the origin. It does not pass to the limit
for solutions of the volume constrained problem.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.Probe

open MeasureTheory Module Filter Topology NonLocalLib.Kernel.Isotropic
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {g : ℝ → ℝ}

/-- Nonnegative radial density of unit mass. -/
structure Density (d : ℕ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  pos : ∀ r, 0 ≤ r → 0 ≤ g r
  supp : ∀ r, 1 < r → g r = 0
  unit_mass : (∫ z : Space d, g ‖z‖) = 1

def rescale (d : ℕ) (g : ℝ → ℝ) (δ r : ℝ) := g (r/δ) / δ^d

theorem Density.rescaled (hg : Density d g) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    Density d (rescale d g δ) where
  meas := (hg.meas.comp (measurable_id.div_const δ)).div_const _
  pos r hr := div_nonneg (hg.pos _ (div_nonneg hr hδ.le)) (by positivity)
  supp r hr := by
    rw [rescale,hg.supp _ (by rw [lt_div_iff₀ hδ,one_mul]; exact h1.trans_lt hr),zero_div]
  unit_mass := by
    have he (z : Space d) : rescale d g δ ‖z‖ = g ‖δ⁻¹ • z‖ / δ^d := by
      rw [rescale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),div_eq_inv_mul ‖z‖]
    simp_rw [he]
    rw [integral_div,Measure.integral_comp_inv_smul_of_nonneg volume
      (fun z : Space d => g ‖z‖) hδ.le,smul_eq_mul,hg.unit_mass,finrank_euclideanSpace_fin,
      mul_one,div_self (by positivity)]

def weight (d : ℕ) (g : ℝ → ℝ) (r : ℝ) := d * g r / r^2

theorem Density.normalized [NeZero d] (hg : Density d g) :
    Profile (Space d) (weight d g) := by
  have he : (fun z : Space d => weight d g ‖z‖ * ‖z‖ ^ 2) =ᵐ[volume]
      (fun z => (d : ℝ) * g ‖z‖) := by
    filter_upwards [volume.ae_ne (0 : Space d)] with z hz
    exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (measurable_const.mul hg.meas).div (measurable_id.pow_const 2)
  · intro r hr
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg.pos r hr)) (sq_nonneg _)
  · intro r hr
    simp [weight,hg.supp r hr]
  · have hi : Integrable (fun z : Space d => g ‖z‖) volume := by
      by_contra h
      exact one_ne_zero (hg.unit_mass.symm.trans (integral_undef h))
    exact (hi.const_mul (d : ℝ)).congr he.symm
  rw [integral_congr_ae he,integral_const_mul,hg.unit_mass,mul_one,finrank_euclideanSpace_fin]

def action (g : ℝ → ℝ) (u : Space d → Space d) (e : Space d) :=
  ∫ z, 2 * (g ‖z‖ / ‖z‖^2) / ‖z‖^2 * ⟪e,z⟫ * ⟪u z - u 0,z⟫

def contraction (e v a b : Space d) :=
  ⟪e,v⟫ * ⟪a,b⟫ + ⟪e,a⟫ * ⟪v,b⟫ + ⟪v,a⟫ * ⟪e,b⟫

-- claim: P5-result-7@1
/-- A test field equal to a rank-one quadratic near zero samples the
unit-mass fourth moment exactly for all small positive horizons. The
factor on the left is d(d+2). This does not identify a limit of
solutions, or assume a choice of the Navier coefficient. -/
theorem quadratic [NeZero d] (hg : Density d g) (e v a b : Space d)
    (u : Space d → Space d) (h : ∀ᶠ z in 𝓝 (0 : Space d), u z - u 0 = (⟪a,z⟫ * ⟪b,z⟫) • v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (d:ℝ) * ((d:ℝ)+2) * action (rescale d g δ) u e = 2 * contraction e v a b := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with δ hδ hδr hδ1
  have hp : 0 < δ := hδ
  let k := rescale d g δ
  have h₄ := (hg.rescaled hp hδ1.le).normalized.fourth e v a b
  rw [finrank_euclideanSpace_fin] at h₄
  have he : (d : ℝ) * action k u e =
      2 * ∫ z, four (weight d k) e v a b z := by
    rw [action,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : ‖z‖ ≤ δ
    · have ht := hr' (show dist z 0 < r by simpa using hz.trans_lt hδr)
      rw [ht,real_inner_smul_left,four,weight]
      ring
    · have ht : k ‖z‖ = 0 := by
        rw [show k = rescale d g δ from rfl,rescale,
          hg.supp _ (by rw [lt_div_iff₀ hp,one_mul]; exact lt_of_not_ge hz),zero_div]
      simp [four,weight,ht]
  change (d:ℝ) * ((d:ℝ)+2) * action k u e = _
  rw [mul_right_comm,he,mul_assoc,h₄,contraction]

#print axioms Density.rescaled
#print axioms Density.normalized
#print axioms quadratic

end NonLocalLib.Application.P5.Probe
