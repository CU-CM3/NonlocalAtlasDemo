module

public import NonLocalLib.Application.N9ProjectionShell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Uniform velocity regularity

Du and Tian, arXiv:1805.08261v2 (2019), Proposition 11, (3.22)–(3.24), pp. 12–13.
https://arxiv.org/pdf/1805.08261v2

The physical L² estimate uses Parseval. Singular kernels give a gain
of two fractional orders, with the data allowed in H^(-α).
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology

local instance sobolevHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {d : ℕ} {δ β ν η K C : ℝ} {L B ω w : ℝ → ℝ} {F : Spectrum d}
variable {α m r l : ℝ}

lemma Hs.to_L2 (h : Hs α F) (hα : 0 ≤ α) (hF : F 0 = 0) :
    Summable fun k => magnitude (F k) ^ 2 := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ h
  intro k
  by_cases hk : k = 0
  · simp [hk,hF,magnitude,weighted]
  exact pow_le_pow_left₀ (mag_nonneg _) (le_mul_of_one_le_left
    (mag_nonneg _) (Real.one_le_rpow (radius_lower hk) hα)) _

lemma weighted_inverse (hν : 0 < ν) (hr : 0 < r) (hl : 0 < l)
    (h : r ^ (2*α) ≤ K * l) :
    r ^ α * (1/l/ν) ≤ K/ν * r ^ (-α) := by
  rw [two_mul, Real.rpow_add hr] at h
  rw [Real.rpow_neg hr.le]
  have hs : 0 < r ^ α := by positivity
  field_simp
  linarith only [h]

lemma smooth_mode (hν : 0 < ν) (E : ∀ r : ℝ, 1 ≤ r → 0 < L r ∧ r ^ (2*α) ≤ K * L r)
    (hK : 0 < K) (B : ℝ → ℝ) (F : Spectrum d) (k : Freq d) :
    weighted α (response ν L B F).1 k ≤ K / ν * weighted (-α) F k := by
  by_cases hk : k = 0
  · have he : weighted α (response ν L B F).1 k = 0 := by
      simp [weighted, response, hk, magnitude]
    rw [he]
    exact mul_nonneg (by positivity) (weighted_nonneg _ _ _)
  have hr := radius_lower hk
  obtain ⟨hl,hi⟩ := E _ hr
  have hp := zero_lt_one.trans_le hr
  simp only [weighted,response,ite_eq_right hk]
  apply (mul_le_mul_of_nonneg_left (speed_norm hk hν hl (F k))
    (Real.rpow_nonneg hp.le α)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weighted_inverse hν hp hl hi) (mag_nonneg _)

theorem sobolev_response (H : Data d ω w β) (hν : 0 < ν)
    (ha : 0 ≤ α) (hc : Coercive d ω α) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ F : Spectrum d,
      F 0 = 0 → Hs (-α) F → ∃ u : VectorSignal d, ∃ P : Freq d → ℂ,
        Exact ν (laplace d ω δ) (gradient d w δ) F (vectorCoeff u,P) ∧
        Hs α (vectorCoeff u) ∧ hsNorm α (vectorCoeff u) ≤ C * hsNorm (-α) F := by
  obtain ⟨K,hK,h⟩ := hc
  obtain ⟨M,_,hs⟩ := H.uniform
  refine ⟨K/ν,by positivity,?_⟩
  intro δ hδ hsml F hF hf
  have hmode : ModeBounds δ M β (laplace d ω δ) (gradient d w δ) :=
    fun r hr => hs δ r hδ hr
  have he := hmode.exact hν hF
  have hL (r : ℝ) (hr : 1 ≤ r) :
      0 < laplace d ω δ r ∧ r ^ (2*α) ≤ K * laplace d ω δ r :=
    ⟨(hmode r hr).diffusion,h δ r hδ hsml hr⟩
  have hresp := estimate_Hs (by positivity : 0 ≤ K/ν) hf
    (smooth_mode hν hL hK (gradient d w δ) F)
  obtain ⟨u,hu⟩ := vector_exists _ (hresp.1.to_L2 ha he.1.2.1)
  refine ⟨u, (response ν (laplace d ω δ) (gradient d w δ) F).2, ?_⟩
  rw [hu]
  exact ⟨he,hresp.1,hresp.2⟩

-- claim: N9-result-3@1
/-- Proposition 11. The L² bound (3.22) holds already under the second
moment hypothesis, hence also for integrable kernels. Under (3.23) the
velocity obeys the full fractional estimate (3.24). Each constant is
independent of the horizon and the load. -/
theorem velocityRegularity (H : Data d ω w β) (hν : 0 < ν) :
    (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : VectorSignal d,
      vectorCoeff f 0 = 0 → ∃ u : VectorSignal d, ∃ P : Freq d → ℂ,
        Exact ν (laplace d ω δ) (gradient d w δ) (vectorCoeff f) (vectorCoeff u,P) ∧
        vectorNorm u ≤ C * vectorNorm f) ∧
    (∀ α m : ℝ, α ∈ Ioo (0 : ℝ) 1 → 0 < m → Singular d ω α m →
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ F : Spectrum d,
        F 0 = 0 → Hs (-α) F → ∃ u : VectorSignal d, ∃ P : Freq d → ℂ,
          Exact ν (laplace d ω δ) (gradient d w δ) F (vectorCoeff u,P) ∧
          Hs α (vectorCoeff u) ∧ hsNorm α (vectorCoeff u) ≤ C * hsNorm (-α) F) := by
  constructor
  · obtain ⟨C,hC,h⟩ := sobolev_response H hν (le_refl 0) H.zeroth_order
    simp only [neg_zero] at h
    refine ⟨C,hC,?_⟩
    intro δ hδ hs f hf
    obtain ⟨u,P,hu,_,hbound⟩ := h δ hδ hs (vectorCoeff f) hf (vector_load f)
    exact ⟨u,P,hu,by simpa only [hsNorm_vector] using hbound⟩
  · intro α m ha hm hs
    exact sobolev_response H hν ha.1.le (H.singular_bound hs hm ha)

#print axioms sobolev_response
#print axioms velocityRegularity

end NonLocalLib.Application.N9.LocalLimit
