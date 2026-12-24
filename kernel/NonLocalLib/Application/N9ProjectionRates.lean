module

public import NonLocalLib.Application.N9ProjectionResponse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Local-limit rates before and after Fourier truncation

Du and Tian, arXiv:1805.08261v2 (2019), Theorem 14, p. 14, and Theorem 17, pp. 17–18.
https://arxiv.org/pdf/1805.08261v2

Both constants are chosen before the horizon, the load and the cutoff.
The local and nonlocal solutions obey the full Fourier system (3.7)–(3.14).
The two estimates use their respective data spaces, including negative
Sobolev exponents for the pressure.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology

local instance rateHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {d : ℕ} {δ β ν η K C : ℝ} {L B ω w : ℝ → ℝ} {F : Spectrum d}

-- claim: N9-result-4@1
/-- Theorem 14, (4.1) and (4.2). In dimensions two and three the normalized
radial kernels yield the local-limit estimates for the unique mean-zero
periodic Fourier solutions. The L² data norm in (4.1) is expressed in
Fourier coordinates and equals the physical vector norm by hsNorm_vector. -/
theorem physicalRates (H : Data d ω w β) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ F : Spectrum d, F 0 = 0 →
      ∃ U V : Pair d,
        Exact ν (fun r => r^2) id F U ∧
        Exact ν (laplace d ω δ) (gradient d w δ) F V ∧
        (Hs 0 F → ∃ u v : VectorSignal d,
          vectorCoeff u = U.1 ∧ vectorCoeff v = V.1 ∧
          vectorNorm (v - u) ≤ C * δ^2 * hsNorm 0 F) ∧
        (∀ η : ℝ, -β ≤ η → Hs η F → ∃ p q : Signal d,
          coeff p = U.2 ∧ coeff q = V.2 ∧
          ‖q - p‖ ≤ C * rate δ η * hsNorm η F) := by
  obtain ⟨K,hK,h⟩ := H.uniform
  have hk : 0 ≤ K := by linarith
  have ha : 0 < factor K := by unfold factor; positivity
  let C := max (factor K / ν) (factor K)
  have hC : 0 < C := ha.trans_le (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro δ hδ F hF
  have hm : ModeBounds δ K β (laplace d ω δ) (gradient d w δ) :=
    fun r hr => h δ r hδ hr
  refine ⟨classicalPair ν F, response ν (laplace d ω δ) (gradient d w δ) F,
    classical_exact hν hF,hm.exact hν hF,?_,?_⟩
  · intro hf
    apply lift_velocity hf (mul_nonneg hC.le (sq_nonneg _)) (classical_speed hν F)
    intro k
    apply (hm.speed_difference hν hδ hk H.exponent F k).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (weighted_nonneg _ _ _)
  · intro η hη hf
    apply lift_pressure hf (mul_nonneg hC.le (rate_pos hδ _).le)
      (classical_pressure (by linarith [H.exponent.2]) ν F)
    intro k
    apply (hm.pressure_difference hδ hk H.exponent hη ν F k).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rate_pos hδ _).le) (weighted_nonneg _ _ _)

lemma truncate_mean (hF : F 0 = 0) (N : ℕ) : truncate N F 0 = 0 := by
  simp [truncate,hF]

lemma polynomial_support {N : ℕ} {U : Pair d}
    (h : Exact ν L B (truncate N F) U) {k : Freq d} (hk : ¬radius k ≤ N) :
    U.1 k = 0 ∧ U.2 k = 0 := by
  let V : Pair d := (truncate N U.1, fun l => if radius l ≤ N then U.2 l else 0)
  have he : Solves ν L B (truncate N F) V := by
    refine ⟨h.1.1,truncate_mean h.1.2.1 N,by simp [V,h.1.2.2.1],?_⟩
    intro j hj
    by_cases hN : radius j ≤ N
    · simpa only [V,truncate,ite_eq_left hN] using h.1.2.2.2 j hj
    · simp [V,truncate,hN,Block,dot]
  have eq := h.2 V he
  have hu := congrFun (congrArg Prod.fst eq) k
  have hp := congrFun (congrArg Prod.snd eq) k
  simpa only [V,truncate,ite_eq_right hk] using And.intro hu.symm hp.symm

lemma is_polynomial {N : ℕ} {u : VectorSignal d} {p : Signal d}
    (h : Exact ν L B (truncate N F) (vectorCoeff u,coeff p)) :
    vectorPolynomial N (vectorCoeff u) = u ∧ project N p = p := by
  constructor
  · apply vector_ext
    rw [vectorPolynomial_coeff]
    funext k
    by_cases hk : radius k ≤ N
    · exact ite_eq_left hk
    · rw [truncate, ite_eq_right hk]
      exact (polynomial_support h hk).1.symm
  · apply coeff_ext
    intro k
    rw [project_coeff]
    by_cases hk : radius k ≤ N
    · exact ite_eq_left hk
    · rw [ite_eq_right hk]
      exact (polynomial_support h hk).2.symm

-- claim: N9-result-6@1
/-- Theorem 17, (5.9) and (5.10), including the printed three-dimensional
case. Both systems solve for the same projected force, are supported on
the cutoff modes with a single constant uniform in N and δ. The pressure
weight is the homogeneous periodic Sobolev norm of that projection. -/
theorem spectralRates (H : Data d ω w β) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∀ F : Spectrum d, F 0 = 0 →
      ∀ η : ℝ, -β ≤ η → ∃ u v : VectorSignal d, ∃ p q : Signal d,
        Exact ν (fun r => r^2) id (truncate N F) (vectorCoeff u,coeff p) ∧
        Exact ν (laplace d ω δ) (gradient d w δ) (truncate N F)
          (vectorCoeff v,coeff q) ∧
        (vectorPolynomial N (vectorCoeff u) = u ∧ project N p = p) ∧
        (vectorPolynomial N (vectorCoeff v) = v ∧ project N q = q) ∧
        vectorNorm (v - u) ≤ C * δ^2 * vectorNorm (vectorPolynomial N F) ∧
        ‖q - p‖ ≤ C * rate δ η * hsNorm η (vectorCoeff (vectorPolynomial N F)) := by
  obtain ⟨C,hC,h⟩ := physicalRates H hν
  refine ⟨C,hC,?_⟩
  intro δ hδ N F hF η hη
  obtain ⟨U,V,hU,hV,hu,hp⟩ := h δ hδ (truncate N F) (truncate_mean hF N)
  obtain ⟨u,v,eu,ev,hv⟩ := hu (truncation_load N F 0)
  obtain ⟨p,q,ep,eq,hq⟩ := hp η hη (truncation_load N F η)
  have h₀ : (vectorCoeff u,coeff p) = U := Prod.ext eu ep
  have h₁ : (vectorCoeff v,coeff q) = V := Prod.ext ev eq
  rw [← h₀] at hU
  rw [← h₁] at hV
  refine ⟨u,v,p,q,hU,hV,is_polynomial hU,is_polynomial hV,?_,?_⟩
  · rw [← hsNorm_vector (vectorPolynomial N F), vectorPolynomial_coeff]
    exact hv
  · rw [vectorPolynomial_coeff]
    exact hq

#print axioms physicalRates
#print axioms spectralRates

end NonLocalLib.Application.N9.LocalLimit
