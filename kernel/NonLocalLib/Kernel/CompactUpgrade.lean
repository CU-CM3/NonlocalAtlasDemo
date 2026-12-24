module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Strong convergence from uniform energy and a compactness estimate

The small horizon cutoff may depend on the interpolation tolerance. The
two-horizon result uses the product of the original filter with itself.
No boundedness of the interpolation constants as the tolerance goes to
zero is required.
-/

public section
namespace NonLocalLib.Kernel.CompactUpgrade
open Filter Topology

variable {ι X Y : Type*} {l : Filter ι}

/-- First fix the energy tolerance. Only then pass to the limit in the
weaker distance. This order matters when the constants blow up. -/
theorem vanish (a b : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hb : Tendsto b l (𝓝 0))
    (bound : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ i in l, a i ^ 2 ≤ δ * M + C * b i ^ 2) :
    Tendsto a l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε ^ 2 / (2 * (M + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C, hC⟩ := bound δ hδ
  have half : δ * M < ε ^ 2 / 2 := by
    unfold δ
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_pos_of_pos hε]
  have conv : Tendsto (fun i => C * b i ^ 2) l (𝓝 0) := by
    simpa using (hb.pow 2).const_mul C
  filter_upwards [hC, conv.eventually_lt_const (by positivity : (0 : ℝ) < ε ^ 2 / 2)] with i hi hs
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> nlinarith only [hi, half, hs, hε]

variable [MetricSpace X] [MetricSpace Y]

theorem strong {u : ι → X} {v : ι → Y} {x : X} {y : Y} {M : ℝ}
    (hM : 0 ≤ M) (hv : Tendsto v l (𝓝 y))
    (estimate : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ i in l,
      dist (u i) x ^ 2 ≤ δ * M + C * dist (v i) y ^ 2) :
    Tendsto u l (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (vanish _ _ hM (tendsto_iff_dist_tendsto_zero.mp hv) estimate)

/-- A strong limit exists even when the estimate cannot be applied to
the difference between the approximate solution and its limiting profile. -/
theorem twoHorizons [CompleteSpace X] [l.NeBot] {u : ι → X} {v : ι → Y} {y : Y}
    {M : ℝ} (hM : 0 ≤ M) (hv : Tendsto v l (𝓝 y))
    (pair : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ p in l ×ˢ l,
      dist (u p.1) (u p.2) ^ 2 ≤ δ * M + C * dist (v p.1) (v p.2) ^ 2) :
    ∃ x : X, Tendsto u l (𝓝 x) := by
  have hb : Tendsto (fun p : ι × ι => dist (v p.1) (v p.2)) (l ×ˢ l) (𝓝 0) := by
    simpa only [Function.comp_def, dist_self] using
      (hv.comp (tendsto_fst (g := l))).dist (hv.comp (tendsto_snd (f := l)))
  have h := vanish (fun p : ι × ι => dist (u p.1) (u p.2)) _ hM hb pair
  apply CompleteSpace.complete (f := map u l)
  refine cauchy_map_iff.mpr ⟨inferInstance, Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
  intro ε hε
  exact h.eventually_lt_const hε

/-- Identify this limit through an injective continuous map. -/
theorem identify [CompleteSpace X] [l.NeBot] {u : ι → X} {x : X} {M : ℝ}
    (J : X → Y) (hc : Continuous J) (hinj : Function.Injective J)
    (hM : 0 ≤ M) (weak : Tendsto (J ∘ u) l (𝓝 (J x)))
    (pair : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ p in l ×ˢ l,
      dist (u p.1) (u p.2) ^ 2 ≤ δ * M + C * dist (J (u p.1)) (J (u p.2)) ^ 2) :
    Tendsto u l (𝓝 x) := by
  obtain ⟨z, hz⟩ := twoHorizons (u := u) hM weak pair
  have eq := hinj (tendsto_nhds_unique (hc.continuousAt.tendsto.comp hz) weak)
  exact eq ▸ hz

/-- Pass a pointwise-in-time squared estimate to the uniform distance. -/
theorem supSquare {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {u v : C(T, X)} {B : ℝ} (hB : 0 ≤ B) (h : ∀ t, dist (u t) (v t) ^ 2 ≤ B) :
    dist u v ^ 2 ≤ B := by
  apply (Real.le_sqrt dist_nonneg hB).mp
  exact (ContinuousMap.dist_le (Real.sqrt_nonneg _)).mpr
    (fun t => (Real.le_sqrt dist_nonneg hB).mpr (h t))

/-- A bound on τ‖v‖² suffices for the strong convergence of τv as τ → 0.
This does not require a uniform unweighted bound on the derivatives. -/
theorem vanishingWeight {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (τ : ι → ℝ) (v : ι → Z) {K : ℝ} (lim : Tendsto τ l (𝓝 0))
    (bound : ∀ᶠ i in l, 0 ≤ τ i ∧ τ i * ‖v i‖ ^ 2 ≤ K) :
    Tendsto (fun i => τ i • v i) l (𝓝 0) := by
  have high : Tendsto (fun i => Real.sqrt (τ i * K)) l (𝓝 0) := by
    simpa using (lim.mul_const K).sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
    (Eventually.of_forall fun i => norm_nonneg _) ?_
  filter_upwards [bound] with i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi.1]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [mul_le_mul_of_nonneg_left hi.2 hi.1]

end NonLocalLib.Kernel.CompactUpgrade
