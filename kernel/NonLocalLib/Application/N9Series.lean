module

public import NonLocalLib.Application.N9
public import NonLocalLib.Kernel.SpectralSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N9 · Velocity and pressure on infinitely many Fourier modes

Du and Tian, arXiv:1805.08261v2, (3.22)–(3.24), (4.1)–(4.2)
and (5.1). The velocity coefficients are after orthogonal projection
onto solenoidal modes. The viscosity is one.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N9Series

open NonLocalLib.Kernel Filter Topology Real NonLocalLib.Application.N9

variable {ι V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    {v : ι → V} {p : ι → P} {r L b F : ι → ℝ} {f g : ι → ℂ}
    {K δ β η : ℝ}

-- claim: N9-result-3@1
/-- Proposition 11 in spectral coordinates, including the integrable
case with weight one. For a multiplier L and positive Sobolev weight
w, the lower bound w² ≤ K L transfers the negative-order load norm
to the positive-order velocity norm. Supply that lower bound from the
kernel, the divergence-free projection, and the orthonormal synthesis. -/
theorem velocity_gain (hv : Orthonormal ℂ v) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hL : ∀ i, 0 < L i)
    (hK : 0 ≤ K) (hgap : ∀ i, w i ^ 2 ≤ K * L i)
    (hf : ∀ i, ‖f i‖ ≤ F i) (hs : Summable fun i => (F i / w i)^2) :
    ‖Spectral.series v f (fun i => w i / L i)‖ ≤
      K * √(∑' i, (F i / w i) ^ 2) := by
  refine Spectral.series_bound hv hK ?_ hs
  intro i
  rw [abs_of_pos (div_pos (hw i) (hL i))]
  refine (mul_le_mul_of_nonneg_left (hf i) (div_pos (hw i) (hL i)).le).trans ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (hL i) (hw i)]
  have h := mul_le_mul_of_nonneg_right (hgap i) ((norm_nonneg _).trans (hf i))
  linarith only [h]

omit [CompleteSpace V] in
/-- An infinite synthesis of differences can be estimated by a common
bound on all finite orthogonal cutoffs. -/
theorem pass {m n : ι → ℝ} {B : ℝ}
    (hs : Tendsto (fun s : Finset ι => Spectral.apply s v f m) atTop
      (𝓝 (Spectral.series v f m)))
    (ht : Tendsto (fun s : Finset ι => Spectral.apply s v f n) atTop
      (𝓝 (Spectral.series v f n)))
    (he : ∀ s, ‖Spectral.apply s v f m - Spectral.apply s v f n‖ ≤ B) :
    ‖Spectral.series v f m - Spectral.series v f n‖ ≤ B :=
  le_of_tendsto (hs.sub ht).norm (Eventually.of_forall he)

lemma amplified {a : ℂ} {c w z : ℝ} (ha : ‖a‖ ≤ z) (hc : 0 < c)
    (h : 1 ≤ K * w * c) : |1 / c| * ‖a‖ ≤ K * (w * z) := by
  rw [abs_of_pos (one_div_pos.mpr hc), ← mul_assoc]
  exact mul_le_mul ((div_le_iff₀ hc).mpr h) ha (norm_nonneg _) ((one_div_pos.mpr hc).le.trans
    ((div_le_iff₀ hc).mpr h))

/-- Low and high frequency estimates of both multipliers with common
constants. The pressure needs the negative beta load weight. -/
lemma uniform (hδ : 0 < δ) (hd : δ ≤ 1) (hK : 0 ≤ K) (hb : β ≤ 1)
    (i : ι) (h : Mode δ (r i) (L i) (b i) K β) :
    1 ≤ K * 1 * L i ∧ 1 ≤ K * (r i ^ (-β)) * b i := by
  have hr := h.frequency
  have hpos := zero_lt_one.trans_le hr
  rcases le_or_gt (δ * r i) 1 with h0 | h0
  · obtain ⟨hL, _, hB, _⟩ := h.low h0
    refine ⟨by rw [mul_one]; exact (one_le_pow₀ hr).trans hL, ?_⟩
    have hp : 1 ≤ r i ^ (-β) * r i := by
      rw [← Real.rpow_add_one hpos.ne']
      exact Real.one_le_rpow hr (by linarith)
    refine hp.trans ((mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ r i ^ (-β))).trans_eq ?_)
    ring
  obtain ⟨hL,hB⟩ := h.high h0
  exact ⟨hL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_one₀ hδ.le hd) hK) h.diffusion.le), hB.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hδ.le hd (sub_nonneg.mpr hb)))
        hK) h.gradient.le)⟩

-- claim: N9-result-5@1
/-- Theorem 15, (5.1). For fixed small horizon, assume Mode bounds
and orthonormal synthesis with the two projected amplitudes bounded by
one forcing envelope F. Derive velocity and pressure convergence in
the Hilbert norms from the L² and H^{−β} load conditions. An increasing
Fourier cutoff enters only through exhaustion of the index set. -/
theorem spectral_convergence (hv : Orthonormal ℂ v) (hp : Orthonormal ℂ p)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hK : 0 ≤ K) (hb : β ≤ 1)
    (h : ∀ i, Mode δ (r i) (L i) (b i) K β)
    (hf : ∀ i, ‖f i‖ ≤ F i) (hg : ∀ i, ‖g i‖ ≤ F i)
    (hs : Summable fun i => F i ^ 2)
    (ht : Summable fun i => (r i ^ (-β) * F i)^2)
    (cut : ℕ → Finset ι) (hc : Tendsto cut atTop atTop) :
    Tendsto (fun N => Spectral.apply (cut N) v f (fun i => 1 / L i)) atTop
      (𝓝 (Spectral.series v f (fun i => 1 / L i))) ∧
    Tendsto (fun N => Spectral.apply (cut N) p g (fun i => 1 / b i)) atTop
      (𝓝 (Spectral.series p g (fun i => 1 / b i))) := by
  have hh (i : ι) := uniform hδ hd hK hb i (h i)
  constructor
  · refine (Spectral.converge hv (B := K) ?_ hs).comp hc
    intro i
    simpa only [one_mul] using amplified (hf i) (h i).diffusion (hh i).1
  · exact (Spectral.converge hp (fun i =>
      amplified (hg i) (h i).gradient (hh i).2) ht).comp hc

-- claim: N9-result-4@1
/-- Theorem 14 with both load conditions imposed together. For the
mode bounds of §§3–4 at unit viscosity, obtain both infinite series
estimates with the same cutoff-independent constants. The local and
nonlocal coefficient series converge in norm. The PDE identification,
Parseval weights and direct radial symbol estimates are inputs. -/
theorem joint_rate (hv : Orthonormal ℂ v) (hp : Orthonormal ℂ p)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hK : 0 ≤ K) (hb : β ∈ Set.Ioo (-1 : ℝ) 1)
    (he : -β ≤ η) (h : ∀ i, Mode δ (r i) (L i) (b i) K β)
    (hf : ∀ i, ‖f i‖ ≤ F i) (hg : ∀ i, ‖g i‖ ≤ F i)
    (hs : Summable fun i => F i ^ 2)
    (ht : Summable fun i => (r i ^ η * F i)^2) :
    ‖Spectral.series v f (fun i => 1 / L i) - Spectral.series v f (fun i => 1 / r i ^ 2)‖ ≤
      factor K * δ ^ 2 * Real.sqrt (∑' i, F i ^ 2) ∧
    ‖Spectral.series p g (fun i => 1 / b i) - Spectral.series p g (fun i => 1 / r i)‖ ≤
      factor K * rate δ η * Real.sqrt (∑' i, (r i ^ η * F i) ^ 2) := by
  have hr (i : ι) := (h i).frequency
  have ha (i : ι) := uniform hδ hd hK hb.2.le i (h i)
  have hw : Summable fun i => (r i ^ (-β) * F i) ^ 2 := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ht
    intro i
    have h0 := zero_lt_one.trans_le (hr i)
    have hF := (norm_nonneg _).trans (hf i)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hr i) he) hF) 2
  have hcut (s : Finset ι) := cutoffIndependent hv hp s r L b F f g hδ hd hK hb he
    (fun i _ => h i) (fun i _ => hf i) (fun i _ => hg i)
  have hfac := factor_nonneg hK
  constructor
  · refine pass (Spectral.converge hv (B := K) ?_ hs)
      (Spectral.converge hv (B := 1) ?_ hs) ?_
    · intro i
      simpa only [one_mul] using amplified (hf i) (h i).diffusion (ha i).1
    · intro i
      have h0 := zero_lt_one.trans_le (hr i)
      rw [one_mul, abs_of_pos (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (one_div_le_one_div_of_le
        zero_lt_one (one_le_pow₀ (hr i)) |>.trans (by simp))).trans (hf i)
    · intro s
      exact (hcut s).1.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hs.sum_le_tsum s (fun _ _ => sq_nonneg _))) (by positivity))
  · refine pass (Spectral.converge hp (fun i => amplified (hg i) (h i).gradient (ha i).2) hw)
      (Spectral.converge hp (B := 1) ?_ hs) ?_
    · intro i
      have h0 := zero_lt_one.trans_le (hr i)
      rw [one_mul, abs_of_pos (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (one_div_le_one_div_of_le
        zero_lt_one (hr i) |>.trans (by simp))).trans (hg i)
    · intro s
      exact (hcut s).2.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (ht.sum_le_tsum s (fun _ _ => sq_nonneg _)))
        (mul_nonneg hfac (Real.rpow_nonneg hδ.le _)))

#print axioms joint_rate
#print axioms velocity_gain
#print axioms spectral_convergence

end NonLocalLib.Application.N9Series
