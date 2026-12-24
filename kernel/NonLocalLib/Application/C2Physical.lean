module

public import NonLocalLib.Kernel.RadialPrincipalValue

/-!
# C2, the physical H¹ rows behind the multiplier

The auxiliary radius r removes a ball at a fixed horizon δ. A principal
value first sends r to zero. The resulting H¹ operator is then studied
as δ tends to zero in the strong L² topology.
-/

public section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology
open scoped SchwartzMap LineDeriv

namespace NonLocalLib.Application.C2Physical

open NonLocalLib.Kernel.RadialDerivative
open NonLocalLib.Kernel.Fractional (exclude)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e : E}

theorem representative_rows (hk : NonLocalLib.Kernel.Isotropic.Profile E k) (he : ‖e‖ = 1)
    (u : Data E) (g : E → ℂ) (hg : g =ᵐ[volume] ⇑(physical u)) :
    ∀ᵐ x,
      Integrable (fun z => edge k e g z x) volume ∧
      (𝓕⁻ (component k e u) : Data E) x = ∫ z, edge k e g z x := by
  filter_upwards [hg, row_integrable_ae hk he u, integral_component_ae hk he u] with x hx hi hv
  have h : (fun z => edge k e (physical u) z x) =ᵐ[volume] fun z => edge k e g z x := by
    filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae hg]
      with z hz
    change g (x + z) = physical u (x + z) at hz
    rw [edge, edge, NonLocalLib.Kernel.Increment.diff, NonLocalLib.Kernel.Increment.diff, hx, hz]
  exact ⟨hi.congr h, hv.trans (integral_congr_ae h)⟩

theorem representative_plus (hk : NonLocalLib.Kernel.Isotropic.Profile E k) (he : ‖e‖ = 1)
    (u : Data E) (g : E → ℂ) (hg : g =ᵐ[volume] ⇑(physical u))
    (ho : Integrable (oddWeight k e)) :
    ∀ᵐ x, Integrable (plus k e g x) volume ∧
      (∫ z, plus k e g x z) = (𝓕⁻ (component k e u) : Data E) x := by
  filter_upwards [hg, ordinary_plus hk he ho u] with x hx hi
  have h : plus k e (physical u) x =ᵐ[volume] plus k e g x := by
    filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae hg]
      with z hz
    change g (x + z) = physical u (x + z) at hz
    rw [plus, plus, hx, hz]
  exact ⟨hi.1.congr h, (integral_congr_ae h).symm.trans hi.2⟩

-- claim: C2-P5.6@2
/-- Proposition 5.6, (5.10) and (5.13a,b), pp. 24–27. For every
H¹ input and each sufficiently small horizon, the physical centered
difference is absolutely integrable in the displacement for almost
every base point, for any representative. It realizes the same L²
class as the Fourier multiplier. The uncentered plus row has this
principal value under symmetric ball exclusion, and its ordinary
integral agrees if the odd coefficient is integrable. Both signs
converge strongly in L² to the distributional derivative and its
negative. No pointwise limit in the horizon is inferred. -/
theorem physicalRows {K : ℝ → ℝ → ℝ} (h : Shrinking E K) (he : ‖e‖ = 1)
    {f : 𝓢'(E, ℂ)} (hf : MemSobolev 1 2 f) :
    ∃ (u v : Data E) (d : ℝ → Data E),
      (u : 𝓢'(E, ℂ)) = f ∧ (v : 𝓢'(E, ℂ)) = ∂_{e} f ∧
      Tendsto d (𝓝[>] 0) (𝓝 v) ∧ Tendsto (fun δ => -d δ) (𝓝[>] 0) (𝓝 (-v)) ∧
      ∀ᶠ δ in 𝓝[>] 0, ∀ g : E → ℂ, g =ᵐ[volume] ⇑u →
        (∀ᵐ x, Integrable (fun z => edge (K δ) e g z x) volume ∧
          d δ x = (∫ z, edge (K δ) e g z x) ∧
          (∀ r : ℝ, 0 < r → Integrable (exclude r (plus (K δ) e g x)) volume) ∧
          Tendsto (fun r => ∫ z, exclude r (plus (K δ) e g x) z)
            (𝓝[>] 0) (𝓝 (d δ x))) ∧
        (Integrable (oddWeight (K δ) e) → ∀ᵐ x, Integrable (plus (K δ) e g x) volume ∧
          (∫ z, plus (K δ) e g x z) = d δ x) := by
  obtain ⟨y, v, hy, hv, hp, hn⟩ := physical_limit h he hf
  refine ⟨physical y, v, fun δ => 𝓕⁻ (component (K δ) e y),
    (physical_realize y).trans hy, hv, hp, hn, ?_⟩
  filter_upwards [h] with δ hδ
  intro g hg
  refine ⟨?_, representative_plus hδ.1 he y g hg⟩
  filter_upwards [representative_rows hδ.1 he y g hg] with x hx
  refine ⟨hx.1, hx.2, fun _ hr => (excluded_plus hδ.1 he hr hx.1).1, ?_⟩
  rw [hx.2]
  refine (NonLocalLib.Kernel.Fractional.exclude_limit hx.1
    (by simp [edge, NonLocalLib.Kernel.Increment.diff])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (excluded_plus hδ.1 he hr hx.1).2.symm

#print axioms physicalRows

end NonLocalLib.Application.C2Physical
