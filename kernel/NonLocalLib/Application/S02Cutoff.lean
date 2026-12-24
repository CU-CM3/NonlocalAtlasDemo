module

public import NonLocalLib.Application.S02Spatial
public import NonLocalLib.Application.S02Path
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# S02 · Exact symmetric singular integral on trigonometric polynomials

The paired second difference is kept intact at the origin. A physical
cutoff ε is imposed in the unscaled distance, not in the unit profile.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open NonLocalLib.Kernel.Symbol
open NonLocalLib.Kernel.Periodic

namespace NonLocalLib.Application.S02

attribute [local instance] period_pos

variable {ρ : ℝ → ℝ} {δ : ℝ}


def radialPair (ρ : ℝ → ℝ) (δ : ℝ) (u : Circle2π → ℂ) (x : Circle2π) (s : ℝ) : ℂ :=
  (ρ (s/δ) : ℂ) / (δ : ℂ) ^ 3 * (2 * u x - u (x+s) - u (x-s))

def physical (ρ : ℝ → ℝ) (δ : ℝ) (u : Circle2π → ℂ) (x : Circle2π) (ε : ℝ) : ℂ :=
  ∫ s in Ioc (0 : ℝ) δ, if ε < s then radialPair ρ δ u x s else 0

def scaled (ρ : ℝ → ℝ) (δ : ℝ) (u : Circle2π → ℂ) (x : Circle2π) (z : ℝ) : ℂ :=
  (ρ z : ℂ) * even.sample (δ*z) u x

theorem scaled_integrable (h : Normalized ρ) (δ : ℝ)
    (s : Finset ℤ) (f : ℤ → ℂ) (x : Circle2π) :
    IntegrableOn (scaled ρ δ (polynomial s f) x) (Ioc 0 1) := by
  have ident (z : ℝ) : scaled ρ δ (polynomial s f) x z =
      ∑ n ∈ s, f n * ((ρ z : ℂ) * (2 * AddCircle.fourier n x -
        AddCircle.fourier n (x + (↑(δ*z) : Circle2π)) -
        AddCircle.fourier n (x - (↑(δ*z) : Circle2π)))) := by
    simp only [scaled, even_sample, polynomial, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  unfold IntegrableOn
  simp_rw [funext ident]
  exact integrable_finsetSum _ fun n _ => (integrable_diffusion_wave h δ n x).const_mul _

theorem physical_scale (hd : 0 < δ) (u : Circle2π → ℂ) (x : Circle2π) (ε : ℝ) :
    physical ρ δ u x ε = (((δ ^ 2)⁻¹ : ℝ) : ℂ) *
      ∫ z in Ioc (0 : ℝ) 1, if ε < δ*z then scaled ρ δ u x z else 0 := by
  let g := fun s => if ε < s then radialPair ρ δ u x s else 0
  have ch := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) g hd.ne'
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hd.le] at ch
  have ch' := congrArg (fun c : ℂ => δ • c) ch
  rw [smul_inv_smul₀ hd.ne'] at ch'
  change (∫ s in Ioc (0 : ℝ) δ, g s) = _
  rw [← ch', Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  dsimp [g]
  split
  · rw [radialPair, mul_div_cancel_left₀ _ hd.ne', scaled, even_sample]
    push_cast
    have hn : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    field_simp
  · simp

/-- In physical distances the symmetric principal value is the
rescaled second-difference operator on the unit interval. -/
theorem physical_limit (h : Normalized ρ) (hd : 0 < δ)
    (s : Finset ℤ) (f : ℤ → ℂ) (x : Circle2π) :
    Tendsto (physical ρ δ (polynomial s f) x) (𝓝[>] 0)
      (𝓝 (diffusion ρ δ (polynomial s f) x)) := by
  let g := scaled ρ δ (polynomial s f) x
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have hi : Integrable g ν := scaled_integrable h δ s f x
  have hl : Tendsto (fun ε => ∫ z, if ε < δ*z then g z else 0 ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z, g z ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖)
      (.of_forall fun ε => ?_) (.of_forall fun ε => ?_) hi.norm ?_
    · exact hi.aestronglyMeasurable.indicator (show MeasurableSet {z | ε < δ*z}
        from measurableSet_lt measurable_const (measurable_const.mul measurable_id))
    · filter_upwards with z
      split <;> simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact tendsto_const_nhds.congr' (((gt_mem_nhds (mul_pos hd hz.1) :
        ∀ᶠ ε in 𝓝 0, ε < δ*z).filter_mono nhdsWithin_le_nhds).mono fun ε hε =>
          by simp only [hε, ↓reduceIte])
  rw [show physical ρ δ (polynomial s f) x =
    fun ε => (((δ ^ 2)⁻¹ : ℝ) : ℂ) * ∫ z, if ε < δ*z then g z else 0 ∂ν from
      funext (physical_scale hd _ _)]
  exact hl.const_mul _

#print axioms physical_limit

end NonLocalLib.Application.S02
