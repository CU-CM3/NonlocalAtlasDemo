module

public import NonLocalLib.Application.H9ContinuePaperIntegral
public import NonLocalLib.Application.H9ContinueWaveCondition

/-!
# H9 · The normalized contour formulas for the two corrected schemes

Jin, Li and Zhou (2017), SIAM J. Sci. Comput. 39, A3129–A3152.
PDF pp. 4–5, 8–10, 17–18 and 20–21.
https://discovery.ucl.ac.uk/id/eprint/10023361/7/Jin_17m1118816.pdf
SHA-256 db75937dbe741c110b8b4f714585b368c1f7d94b31219a7558b927dfefb09a8d.

The continuous Laplacian and its Galerkin approximations enter through
their graph and the existence part of (3). Data may be arbitrary
samples and initial derivatives, since the formulas use no estimates
on those data. The sampled remainders are extended by zero after N.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k : ℕ} {α β ρ τ δ R θ s : ℝ} {z u : ℂ} {cfl : Prop}

section Subdiffusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {M : Submodule ℂ (E × E)}
  {n N : ℕ} {v Av : E} {U AU f D : ℕ → E} {a : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

-- claim: H9-t2-3@1
/-- The three normalized integrals in (14). The outer Taylor
index runs through k−2 and the inner starting-correction index
runs through k−1, as derived from (7)–(9) in Appendix B. -/
theorem appendixB (ht : 0 < τ) (hd : 0 < δ) (hd' : τ*δ ≤ Real.pi)
    (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 1)
    (hQ : ∀ w ∈ slitPlane, hasInverse M w) (hv : graph M v Av)
    (hU : ∀ j ≤ n, graph M (U j) (AU j))
    (h₀ : U 0 = v) (ha₀ : AU 0 = Av) (hn : n ≤ N)
    (step : ∀ j, 0 < j → j ≤ n → SubStep k τ α (k-2) v Av D f U AU a b j) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2),
      U n - v =
        paperIntegral τ δ (cutoffRadius τ θ) θ n (fun z =>
          mu k a z • kernel α (inverseAt M) (symbol k τ z) (Av + f 0)) +
        paperIntegral τ δ (cutoffRadius τ θ) θ n (fun z =>
          symbol k τ z • kernel α (inverseAt M) (symbol k τ z) (subModes k (k-2) τ b D z)) +
        paperIntegral τ δ (cutoffRadius τ θ) θ n (fun z =>
          symbol k τ z • kernel α (inverseAt M) (symbol k τ z)
            ((τ:ℂ) • prefixSum (subRemainder τ (k-2) D f) N z)) := by
  filter_upwards [cutoff_near ht hd hd',(tilt_small zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with θ g h
  have hthin : Real.exp (-(2*τ*cutoffRadius τ θ*Real.cos θ)) ≤ 17/16 := by
    rw [g.exponent]
    exact h.1
  have hQ' : ∀ w ∈ slitPlane, Resolvent (graph M) w (inverseAt M w) := fun w hw => (hQ w hw).spec
  have ha₁ := g.subdiffusion ha ha' hk hk' hthin hQ'
  have he := subdiffusion g ha ha' hk hk' hthin hQ' hv hU h₀ ha₀ hn step
  rw [ha₁.constant,ha₁.modes,ha₁.remainder] at he
  exact he

#print axioms appendixB

end Subdiffusion

section Wave

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] {M : Submodule ℂ (H × H)}
  {n N : ℕ} {v Av u Au : H} {U AU g D : ℕ → H}
  {a c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

-- claim: H9-t3-3@1
/-- The four normalized integrals (29) derived from (26) and
Condition 3.1. In this notation the velocity b is u, D i means
f^(i)(0), and g is the sampled primitive of f. The fourth term
contains the square of δτ. -/
theorem formula29 (ht : 0 < τ) (hd : 0 < δ) (hd' : τ*δ ≤ Real.pi)
    (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (hc : condition k τ α M) (hQ : ∀ w ∈ slitPlane, hasInverse M w)
    (hv : graph M v Av) (hu : graph M u Au) (hU : ∀ j ≤ n, graph M (U j) (AU j))
    (h₀ : U 0 = v) (ha₀ : AU 0 = Av) (hg : g 0 = 0) (hn : n ≤ N)
    (step : ∀ j, 0 < j → j ≤ n →
      WaveStep k τ α (k-2) v Av u Au D g U AU a c b j) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2),
      waveIncrement τ v u U n =
        paperIntegral τ δ (cutoffRadius τ θ) θ n (fun z =>
          mu k a z • kernel α (inverseAt M) (symbol k τ z) Av) +
        paperIntegral τ δ (cutoffRadius τ θ) θ n (fun z =>
          symbol k τ z • kernel α (inverseAt M) (symbol k τ z)
            (((moment 1 z + correction k c z)*(τ:ℂ)^2) • Au)) +
        paperIntegral τ δ (cutoffRadius τ θ) θ n (fun z =>
          symbol k τ z • kernel α (inverseAt M) (symbol k τ z)
            (waveModes k (k-2) τ b D z)) +
        paperIntegral τ δ (cutoffRadius τ θ) θ n (fun z =>
          (symbol k τ z)^2 • kernel α (inverseAt M) (symbol k τ z)
            ((τ:ℂ) • prefixSum (waveRemainder τ (k-2) D g) N z)) := by
  have h := hc.admissible hk hk' (zero_lt_one.trans ha) ha' hQ
  filter_upwards [cutoff_near ht hd hd',h.filter_mono nhdsWithin_le_nhds,
    wave_condition ht hd hd' hk hk' ha ha' hc hQ hv hu hU h₀ ha₀ hg hn step] with θ hs had he
  have ha₁ := had _ _ hs
  rw [ha₁.constant,ha₁.velocity,ha₁.wave_modes,ha₁.wave_remainder] at he
  exact he

#print axioms formula29

end Wave
end NonLocalLib.Application.H9Continue
