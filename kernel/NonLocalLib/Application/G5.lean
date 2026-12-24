module

public import NonLocalLib.Kernel.Transport
public import NonLocalLib.Kernel.Gamma

/-!
# G5 · Transport of graph total variation

García Trillos and Slepčev, 2014 manuscript, Section 5.1, (60)–(61).
Work on one sample outcome. A transport map and a bound for its essential
displacement are the inputs. The cached author manuscript was read at its
indexed address; the historical file hash was not independently reproduced.
-/

public section
namespace NonLocalLib.Application.G5
open MeasureTheory Filter Topology NonLocalLib.Kernel.Transport

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {u : X → ℝ} {δ ε : ℝ}

-- claim: G5-t1-1@1
/-- Theorem 1.1, characteristic kernel of the unit ball.
Move both endpoints, estimate the two radii and retain the d + 1
scaling. The target probability may be empirical. The random matching
theorem, general radial kernels and the BV limit are separate inputs. -/
theorem radius (d : ℕ) (ht : MeasurePreserving T μ ν) (hu : MemLp u 1 ν)
    (hd : ∀ᵐ x ∂μ, dist x (T x) ≤ δ) (hδ : 0 ≤ δ) (he : 2 * δ < ε) :
    ((ε - 2*δ) / ε)^(d+1) * energy μ d 1 (ε-2*δ) (u ∘ T) ≤ energy ν d 1 ε u ∧
    energy ν d 1 ε u ≤ ((ε + 2*δ) / ε)^(d+1) * energy μ d 1 (ε+2*δ) (u ∘ T) :=
  sandwich (p := 1) ht (by simpa using hu) hd hδ he d

#print axioms radius

open NonLocalLib.Kernel.Gamma

-- claim: G5-t1-2@1
/-- Theorem 1.2, passage from continuum compactness to graph
compactness for the unit-ball kernel. Assume the continuum compactness
criterion for bounded norms and energies at radii tending to zero.
Produce an actual subsequence and a coupling whose joint transportation
and L¹ error tends to zero. Sampling and matching are external. -/
theorem compactness (d : ℕ) {e r : ℕ → ℝ} {ν : ℕ → Measure X}
    [∀ n, IsProbabilityMeasure (ν n)] (T : ℕ → X → X) (u : ℕ → X → ℝ)
    (ht : ∀ n, MeasurePreserving (T n) μ (ν n))
    (disp : ∀ n, ∀ᵐ x ∂μ, dist x (T n x) ≤ r n) (hr : ∀ n, 0 ≤ r n)
    (he : ∀ n, 0 < e n) (small : Tendsto e atTop (𝓝 0))
    (rate : Tendsto (fun n => r n / e n) atTop (𝓝 0))
    (hu : ∀ n, Integrable (u n) (ν n)) (M : ℝ)
    (bound : ∀ n, (∫ x, ‖u n x‖ ∂ν n) ≤ M)
    (graph : ∀ n, energy (ν n) d 1 (e n) (u n) ≤ M)
    (continuum : ∀ (w : ℕ → X → ℝ) (s : ℕ → ℝ) (hw : ∀ n, Integrable (w n) μ),
      Tendsto s atTop (𝓝 0) → (∀ n, (∫ x, ‖w n x‖ ∂μ) ≤ M) →
      (∀ᶠ n in atTop, 0 < s n ∧ energy μ d 1 (s n) (w n) ≤ 2*M) →
      Precompact (fun n => (hw n).toL1 (w n))) :
    ∃ (v : Lp ℝ 1 μ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun i =>
        (∫ x, dist x (T (φ i) x) ∂μ) +
        ∫ x, ‖u (φ i) (T (φ i) x) - v x‖ ∂μ) atTop (𝓝 0) := by
  let w := fun n => u n ∘ T n
  have hL (n : ℕ) : MemLp (u n) (↑(1 : ℕ)) (ν n) := by
    simpa using memLp_one_iff_integrable.mpr (hu n)
  have hw (n : ℕ) : Integrable (w n) μ :=
    ((ht n).integrable_comp (hu n).aestronglyMeasurable).mpr (hu n)
  have hb (n : ℕ) : (∫ x, ‖w n x‖ ∂μ) ≤ M := by
    have h := norm_preserved (ht n) (hL n)
    simp only [pow_one] at h
    exact h.trans_le (bound n)
  have hsmall : Tendsto r atTop (𝓝 0) := by
    have h := rate.mul small
    rw [mul_zero] at h
    exact h.congr fun n => div_mul_cancel₀ _ (he n).ne'
  have hs : Tendsto (fun n => e n - 2*r n) atTop (𝓝 0) := by
    simpa using small.sub (hsmall.const_mul 2)
  have hc := continuum w _ hw hs hb (uniform he hr rate ht disp hL graph)
  obtain ⟨v,φ,hφ,ht'⟩ := hc.cluster
  refine ⟨v,φ,hφ,?_⟩
  have tr : Tendsto (fun n => ∫ x, dist x (T n x) ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
      (fun _ => integral_nonneg fun _ => dist_nonneg)
      (fun n => close_cost (ht n) (disp n))
  have ht'' := (tr.comp hφ.tendsto_atTop).add (tendsto_iff_norm_sub_tendsto_zero.mp ht')
  rw [zero_add] at ht''
  apply ht''.congr
  intro i
  dsimp only [Function.comp_apply]
  congr 1
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((hw (φ i)).toL1 _) v,
    Integrable.coeFn_toL1 (hw (φ i))] with x hx hx'
  rw [hx, Pi.sub_apply, hx']
  rfl

#print axioms compactness

end NonLocalLib.Application.G5
