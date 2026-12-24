module

public import NonLocalLib.Kernel.RadialPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform decay without a quantitative modulus

The domain of centers can be a subtype, for example a compactly
contained subdomain. The two coefficients are allowed to diverge as
their arguments tend to zero. The order of choices is essential.
-/

public section
open Filter Topology Set

namespace NonLocalLib.Kernel.RadialPotential

variable {X : Type*} {M E : ℝ → X → ℝ} {C H α : ℝ}

theorem Small.mul (h : Small M) (hc : 0 ≤ C) :
    Small (fun t x => C * M t x) := by
  intro ε he
  rcases hc.eq_or_lt with rfl | hc
  · exact Eventually.of_forall fun t x => by simpa using he
  filter_upwards [h _ (div_pos he hc)] with r hr x
  exact (lt_div_iff₀' hc).mp (hr x)

/-- Uniform decay of an excess at *every* sufficiently small radius.
The scale σ is fixed before choosing δ and then bounding the density.
In particular no boundedness of B or D near zero is needed. -/
theorem small_excess {B : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (ha : 0 < α)
    (hd : ∀ σ ∈ Ioo 0 1, ∀ δ ∈ Ioo 0 1, 0 ≤ D σ δ)
    (hstep : ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, E (σ*r) x ≤
        H * σ^α + B σ * δ + D σ δ * M r x)
    (hm : Small M) : Small E := by
  intro ε he
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have third : 0 < ε / 3 := by positivity
  have unit : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hpow : Tendsto (fun t : ℝ => H * t ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne', mul_zero, Function.comp_apply] using
      (((Real.continuous_rpow_const ha.le).tendsto 0).comp ht).const_mul H
  obtain ⟨σ, hs, hσ⟩ := (unit.and (hpow.eventually (gt_mem_nhds third))).exists
  have hlin : Tendsto (fun t : ℝ => B σ * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (B σ)
  obtain ⟨δ, hd', hδ⟩ := (unit.and (hlin.eventually (gt_mem_nhds third))).exists
  have hscale := scaled (inv_pos.mpr hs.1)
  filter_upwards [hscale.eventually (hstep σ hs δ hd'),
    hscale.eventually (hm.mul (hd σ hs δ hd') _ third)] with r hr hm' x
  have h := hr x
  change E (σ * (σ⁻¹ * r)) x ≤ _ at h
  rw [mul_inv_cancel_left₀ hs.1.ne'] at h
  change H * σ ^ α < ε / 3 at hσ
  change B σ * δ < ε / 3 at hδ
  have last : D σ δ * M (σ⁻¹ * r) x < ε / 3 := hm' x
  linarith

/-- A uniform comparison with a continuous averaging family recovers a
continuous representative. No rate is imposed on either control term. -/
theorem continuous_of_average [TopologicalSpace X] {u : X → ℝ} {A : ℝ → X → ℝ}
    (hc : 0 ≤ C) (hE : Small E) (hM : Small M)
    (havg : ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (A r))
    (hcmp : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, |u x - A r x| ≤ C * (E r x + M r x)) :
    TendstoUniformly A u (𝓝[>] (0 : ℝ)) ∧ Continuous u := by
  suffices h : TendstoUniformly A u (𝓝[>] (0 : ℝ)) from ⟨h, h.continuous havg.frequently⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  have hh : 0 < ε/2 := by positivity
  filter_upwards [hcmp, hE.mul hc _ hh, hM.mul hc _ hh] with r cmp er mr x
  rw [Real.dist_eq]
  exact (cmp x).trans_lt (by rw [mul_add]; linarith [er x, mr x])

end NonLocalLib.Kernel.RadialPotential
