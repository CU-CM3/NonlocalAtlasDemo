module

public import NonLocalLib.Kernel.PairEnergy
public import NonLocalLib.Kernel.GaussianContrasts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# L12: the one-time Gaussian coercivity coefficient

Lu, Zhong, Tang and Maggioni (2019), (6), Theorem 3.1 and Lemma 3.2,
PDF pp. 4–5. https://par.nsf.gov/servlets/purl/10101425
SHA-256 56f3107d81f4e5f1249d3f5ac35a7f2c4a1df9ce43e1a7eba62e2df075d0ced0.

A configuration is modeled by linear observations X i of a Gaussian
vector. Use coordinate maps for the actual configuration. The reference
Gaussian ν has the excess covariance, λI in the isotropic case. The
radial law is obtained by pushforward, without a formula for its density.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.L12
open NonLocalLib.Kernel NonLocalLib.Kernel.GaussianContrasts MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {Ω E ι : Type*}
  [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def force (φ : ℝ → ℝ) (x : E) : E := φ ‖x‖ • x

def distances (ν : Measure E) : Measure ℝ :=
  (ν.prod ν).map (fun p : E × E => ‖p.1 - p.2‖)

def diagonal (ν : Measure E) (φ : ℝ → ℝ) : ℝ :=
  ∫ r, (r * φ r)^2 ∂distances ν

def mixed (ν : Measure E) (φ : ℝ → ℝ) : ℝ :=
  ∫ x, ‖∫ y, force φ (x-y) ∂ν‖^2 ∂ν

/-- The two normalizations in (6), including the zero self-interaction. -/
def energy [Fintype ι] (P : Measure Ω) (X : ι → Ω →L[ℝ] E) (φ : ℝ → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∫ ω,
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j, force φ (X i ω - X j ω)‖^2 ∂P

def coefficient (N : ℕ) (c : ℝ) : ℝ :=
  (((N:ℝ) - 1) * ((N:ℝ) - 2) * c + ((N:ℝ) - 1)) / (N:ℝ)^2

variable {P : Measure Ω} {ν : Measure E} {φ : ℝ → ℝ}
  {X : ι → Ω →L[ℝ] E} {B : StrongDual ℝ E → StrongDual ℝ E → ℝ}
  [CompleteSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] in
theorem force_measurable (hf : Measurable φ) : Measurable (force (E := E) φ) :=
  (hf.comp measurable_norm).smul measurable_id

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem force_sq (φ : ℝ → ℝ) (x : E) : ‖force φ x‖^2 = (‖x‖ * φ ‖x‖)^2 := by
  rw [force, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_comm]

variable [IsGaussian P] [IsGaussian ν] [DecidableEq ι] {i j k : ι}

omit [CompleteSpace E] [IsGaussian ν] in
theorem reference (hf : Measurable φ)
    (hm : MemLp (fun r => r * φ r) 2 (distances ν)) :
    MemLp (force φ ∘ pair E) 2 (ν.prod ν) ∧
    (∫ p : E × E, ‖force φ (pair E p)‖^2 ∂ν.prod ν) = diagonal ν φ := by
  let d := fun p : E × E => ‖p.1 - p.2‖
  have hd : Measurable d := by unfold d; fun_prop
  have hM : MemLp ((fun r => r * φ r) ∘ d) 2 (ν.prod ν) := hm.comp_of_map hd.aemeasurable
  have hp : ∀ p : E × E, ‖force φ (pair E p)‖^2 = (d p * φ (d p))^2 :=
    fun p => force_sq _ _
  refine ⟨?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm
      ((force_measurable hf).comp (pair E).continuous.measurable).aestronglyMeasurable).mpr
    simp only [Function.comp_apply, hp]
    exact hM.integrable_sq
  · rw [diagonal, distances, integral_map hd.aemeasurable
      (show Measurable (fun r => (r * φ r)^2) by fun_prop).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall hp)

theorem row_entry (a : Profile P X ν B) (hij : i ≠ j) (hf : Measurable φ)
    (hm : MemLp (fun r => r * φ r) 2 (distances ν)) :
    MemLp (fun ω => force φ (X i ω - X j ω)) 2 P ∧
      (∫ ω, ‖force φ (X i ω - X j ω)‖^2 ∂P) = diagonal ν φ := by
  have he := a.pair_law hij
  have ht := (X i - X j).continuous.aemeasurable (μ := P)
  have hs := (pair E).continuous.aemeasurable (μ := ν.prod ν)
  have hF := force_measurable (E := E) hf
  obtain ⟨hr, hd⟩ := reference hf hm
  have hsq : Measurable (fun x : E => ‖force φ x‖^2) := hF.norm.pow_const _
  refine ⟨?_, ?_⟩
  · exact (memLp_map_measure_iff hF.aestronglyMeasurable ht).mp
      (by rw [he]; exact (memLp_map_measure_iff hF.aestronglyMeasurable hs).mpr hr)
  · change (∫ ω, ‖force φ ((X i - X j) ω)‖^2 ∂P) = _
    rw [← integral_map ht hsq.aestronglyMeasurable, he,
      integral_map hs hsq.aestronglyMeasurable, hd]

theorem cross_entry (a : Profile P X ν B) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hf : Measurable φ) (hm : MemLp (fun r => r * φ r) 2 (distances ν)) :
    (∫ ω, ⟪force φ (X i ω - X j ω), force φ (X i ω - X k ω)⟫ ∂P) = mixed ν φ := by
  let g := fun p : E × E => ⟪force φ p.1, force φ p.2⟫
  have hF := force_measurable (E := E) hf
  have hG (μ : Measure (E × E)) : AEStronglyMeasurable g μ :=
    ((hF.comp measurable_fst).aestronglyMeasurable).inner
      (hF.comp measurable_snd).aestronglyMeasurable
  let T := (X i - X j).prod (X i - X k)
  have ht := T.continuous.aemeasurable (μ := P)
  have hs := (triple E).continuous.aemeasurable (μ := ν.prod (ν.prod ν))
  have he : P.map T = (ν.prod (ν.prod ν)).map (triple E) := a.triple_law hij hik hjk
  have hi : Integrable (g ∘ T) P := PairEnergy.integrable_inner
    (row_entry a hij hf hm).1 (row_entry a hik hf hm).1
  have hi' : Integrable (g ∘ triple E) (ν.prod (ν.prod ν)) := by
    apply (integrable_map_measure (hG _) hs).mp
    rw [← he]
    exact (integrable_map_measure (hG _) ht).mpr hi
  have hpair := (reference hf hm).1.integrable (by norm_num)
  change (∫ ω, g (T ω) ∂P) = _
  rw [← integral_map ht (hG _), he, integral_map hs (hG _)]
  exact PairEnergy.shared_center (fun x y => force φ (x-y)) hpair hi'

variable [Fintype ι]

/-- Exact energy, with no compactness or sign assumption on φ. -/
theorem identity (a : Profile P X ν B) (hN : 1 < Fintype.card ι)
    (hf : Measurable φ) (hm : MemLp (fun r => r * φ r) 2 (distances ν)) :
    energy P X φ = (((Fintype.card ι : ℝ)-1) * diagonal ν φ +
      ((Fintype.card ι : ℝ)-1) * ((Fintype.card ι : ℝ)-2) * mixed ν φ) /
      (Fintype.card ι : ℝ)^2 := by
  let N : ℝ := Fintype.card ι
  have hn : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  let K := ((N-1) * diagonal ν φ + (N-1) * (N-2) * mixed ν φ) / N^2
  have hrow (i : ι) : (∫ ω, ‖N⁻¹ • ∑ j, force φ (X i ω - X j ω)‖^2 ∂P) = K := by
    let s := Finset.univ.erase i
    let u := fun (j : ι) (ω : Ω) => force φ (X i ω - X j ω)
    have hne (j : ι) (hj : j ∈ s) : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hu (j : ι) (hj : j ∈ s) := row_entry a (hne j hj) hf hm
    have hjk (j : ι) (hj : j ∈ s) (k : ι) (hk : k ∈ s) (hn : j ≠ k) :=
      cross_entry a (hne j hj) (hne k hk) hn hf hm
    have he := PairEnergy.equal_moments (u := u) (s := s) (D := diagonal ν φ)
      (B := mixed ν φ) (fun j hj => (hu j hj).1) (fun j hj => (hu j hj).2) hjk N⁻¹
    have hs : (s.card : ℝ) = N - 1 := by
      rw [show s.card = Fintype.card ι - 1 by
        simp [s, Finset.card_erase_of_mem], Nat.cast_sub hN.le, Nat.cast_one]
    have hs' (ω : Ω) : (∑ j ∈ s, u j ω) = ∑ j, force φ (X i ω - X j ω) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      simp [u, force]
    simp_rw [hs', hs] at he
    rw [he]
    unfold K
    ring
  change N⁻¹ * (∑ i, ∫ ω, ‖N⁻¹ • ∑ j, force φ (X i ω - X j ω)‖^2 ∂P) = K
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn.ne', one_mul]

theorem from_mixed (a : Profile P X ν B) (hN : 1 < Fintype.card ι)
    (hf : Measurable φ) (hm : MemLp (fun r => r * φ r) 2 (distances ν))
    {c : ℝ} (h : c * diagonal ν φ ≤ mixed ν φ) :
    coefficient (Fintype.card ι) c * diagonal ν φ ≤ energy P X φ := by
  rw [identity a hN hf hm, coefficient, div_mul_eq_mul_div]
  have hn : 2 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hN
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hp : 0 ≤ ((Fintype.card ι : ℝ)-1) * ((Fintype.card ι : ℝ)-2) :=
    mul_nonneg (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h hp]

/-- A positive normalized mixed bound gives a positive constant uniform
in the number of particles. -/
theorem uniform {N : ℕ} (hN : 1 < N) {c : ℝ} (hc : 0 < c) :
    0 < min c (1/2) / 2 ∧ min c (1/2) / 2 ≤ coefficient N c := by
  have hn : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  let d := min c (1/2)
  have hd : 0 < d := lt_min hc (by norm_num)
  refine ⟨half_pos hd, (le_div_iff₀ (show 0 < (N : ℝ)^2 by positivity)).mpr ?_⟩
  have h1 : (N:ℝ) * d ≤ ((N:ℝ)-2)*c + 1 := by
    have hd' : d ≤ 1/2 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_left (show d ≤ c from min_le_left _ _)
      (show 0 ≤ (N:ℝ)-2 by linarith)]
  have h2 := mul_le_mul (show (N:ℝ)/2 ≤ (N:ℝ)-1 by linarith) h1
    (mul_nonneg (Nat.cast_nonneg _) hd.le) (by linarith)
  change d / 2 * _ ≤ _
  linarith only [h2]

-- claim: L12-t3-1@2
/-- One observation time. For linear observations of a Gaussian vector
with common projected means and common off-diagonal covariance, an
explicit Gaussian ν realizes the diagonal excess covariance (λI in
the article). This proves the unconditional (N−1)/N² bound and the full
coefficient from any normalized mixed-moment bound c. The pair and
triple laws, positivity of the mixed term and all finite counts are
derived. The reference ν, measurable interaction and square-integrable
radial datum are inputs. Strict positivity for compact hypothesis classes
and sharpness of zero for the full class are not established. -/
theorem gaussian_coercivity (a : Profile P X ν B) (hN : 1 < Fintype.card ι)
    (hf : Measurable φ) (hm : MemLp (fun r => r * φ r) 2 (distances ν)) :
    (((Fintype.card ι : ℝ)-1) / (Fintype.card ι : ℝ)^2) * diagonal ν φ ≤ energy P X φ ∧
    ∀ c : ℝ, c * diagonal ν φ ≤ mixed ν φ →
      coefficient (Fintype.card ι) c * diagonal ν φ ≤ energy P X φ := by
  refine ⟨?_, fun _ hc => from_mixed a hN hf hm hc⟩
  have h : 0 * diagonal ν φ ≤ mixed ν φ := by
    rw [zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  simpa [coefficient] using from_mixed a hN hf hm h

#print axioms gaussian_coercivity
#print axioms identity
#print axioms uniform

end NonLocalLib.Application.L12
