module

public import NonLocalLib.Application.I6FifthRays
public import NonLocalLib.Application.I6FifthProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry of a straight boundary collar and its weighted L² estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {τ : Measure (Plane d)} {L δ : ℝ}

/-- A boundary chart in integral form. Rays start on the boundary and
fill an interior strip of width comparable to δ. The measure comparisons
are required only on nonnegative continuous scalar tests. The mask
records both the discarded set and the cost of changing the cutoff. -/
structure Collar (T : Board d h C N ι σ) (τ : Measure (Plane d)) (L δ : ℝ) where
  cut : Field d
  interior_cut : tsupport cut.u ⊆ interior (body T)
  size : ∀ x, |cut.u x| ≤ 1
  rays : Measure (Ray d)
  length : ∀ᵐ z ∂rays, ‖z.2‖ ≤ L * δ
  entry : ∀ g : Plane d → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
    Integrable (fun z => g z.1) rays ∧ (∫ z, g z.1 ∂rays) ≤ L * ∫ x, g x ∂τ
  bulk : ∀ g : Plane d → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
    Integrable (sample g) rays ∧ δ * (∫ z, sample g z ∂rays) ≤ L * ∫ x, g x ∂baseVol T
  cover : ∀ g : Plane d → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
    (∫ x, mask cut δ x * g x ∂baseVol T) ≤ L * δ * ∫ z, sample g z ∂rays

def collars (T : Board d h C N ι σ) (τ : Measure (Plane d)) (L : ℝ) :=
  1 ≤ L ∧ ∀ δ ∈ Ioc (0:ℝ) 1, Nonempty (Collar T τ L δ)

theorem sample_sq (f : Field d) (z : Ray d) {b : ℝ} (hb : ‖z.2‖ ≤ b) :
    sample (fun x => ‖f.u x‖^2) z ≤
      2 * (‖f.u z.1‖^2 + b^2 * sample (fun x => ‖f.grad x‖^2) z) := by
  let c := 2 * (‖f.u z.1‖^2 + b^2 * sample (fun x => ‖f.grad x‖^2) z)
  have hi : IntegrableOn (fun t => ‖f.u (walk z t)‖^2) (Icc (0:ℝ) 1) :=
    ((f.cont.comp (walk_cont z)).norm.pow 2).continuousOn.integrableOn_Icc
  apply (integral_mono_ae hi (integrableOn_const (C := c) (by finiteness)) ?_).trans_eq
  · rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,one_smul]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  have he := ray_dist f z hb ht
  simp only [c,Real.norm_eq_abs,sq_abs] at he ⊢
  nlinarith only [he,sq_nonneg (2*f.u z.1 - f.u (walk z t))]

namespace Collar
variable (R : Collar T τ L δ)

theorem sample_estimate (f : Field d) :
    (∫ z, sample (fun x => ‖f.u x‖^2) z ∂R.rays) ≤
      2 * (L * (∫ x, ‖f.u x‖^2 ∂τ) + (L*δ)^2 *
      ∫ z, sample (fun x => ‖f.grad x‖^2) z ∂R.rays) := by
  obtain ⟨hu,hu'⟩ := R.entry (fun x => ‖f.u x‖^2) (f.cont.norm.pow 2) (fun _ => sq_nonneg _)
  have hg := (R.bulk (fun x => ‖f.grad x‖^2) (f.cgrad.norm.pow 2) (fun _ => sq_nonneg _)).1
  have hi := (R.bulk (fun x => ‖f.u x‖^2) (f.cont.norm.pow 2) (fun _ => sq_nonneg _)).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add hu' le_rfl) zero_le_two)
  rw [← integral_const_mul,← integral_add hu (hg.const_mul _),← integral_const_mul]
  exact integral_mono_ae hi ((hu.add (hg.const_mul _)).const_mul _)
    (R.length.mono fun z hz => sample_sq f z hz)

theorem weighted (hL : 1 ≤ L) (hd : 0 < δ) (f : Field d) :
    (∫ x, mask R.cut δ x * ‖f.u x‖^2 ∂baseVol T) ≤
      2*L^4 * (δ * (∫ x, ‖f.u x‖^2 ∂τ) + δ^2 * (∫ x, ‖f.grad x‖^2 ∂baseVol T)) := by
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have he := R.cover (fun x => ‖f.u x‖^2) (f.cont.norm.pow 2) (fun _ => sq_nonneg _)
  have hv := (R.bulk (fun x => ‖f.grad x‖^2) (f.cgrad.norm.pow 2) (fun _ => sq_nonneg _)).2
  have hu : 0 ≤ ∫ x, ‖f.u x‖^2 ∂τ := integral_nonneg (fun _ => sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hL (by decide : 2 ≤ 4)) (mul_nonneg hd.le hu)
  have h₂ := mul_le_mul_of_nonneg_left hv (show 0 ≤ L^3*δ^2 by positivity)
  apply (he.trans (mul_le_mul_of_nonneg_left (R.sample_estimate f) (by positivity))).trans
  nlinarith only [h₁,h₂]

#print axioms weighted

end Collar

end NonLocalLib.Application.I6.Graded.Fifth
