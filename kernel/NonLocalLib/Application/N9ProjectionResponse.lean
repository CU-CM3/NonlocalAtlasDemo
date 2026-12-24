module

public import NonLocalLib.Application.N9ProjectionSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Mean-zero periodic Stokes responses

Du and Tian, arXiv:1805.08261v2 (2019), (2.1)–(2.3), (3.7)–(3.14), (4.1)–(4.2).
https://arxiv.org/pdf/1805.08261v2

We use the Fourier formulation of both periodic equations. The velocity
and pressure components are synthesized independently, so the pressure
bound still accepts H^η forces with η < 0. The block equations identify
both components for every mode, including the common zero-mean convention.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology

local instance normalizedHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {d : ℕ} {δ β ν η K C : ℝ} {L B ω w : ℝ → ℝ} {F : Spectrum d}

abbrev Pair (d : ℕ) := Spectrum d × (Freq d → ℂ)

/-- Periodic Stokes equations in frequency space. -/
def Solves (ν : ℝ) (L B : ℝ → ℝ) (F : Spectrum d) (U : Pair d) : Prop :=
  F 0 = 0 ∧ U.1 0 = 0 ∧ U.2 0 = 0 ∧ ∀ k ≠ 0,
    Block ν (L (radius k)) (B (radius k)) k (F k) (U.1 k) (U.2 k)

/-- The solution is characterized by the equations and uniqueness together. -/
def Exact (ν : ℝ) (L B : ℝ → ℝ) (F : Spectrum d) (U : Pair d) : Prop :=
  Solves ν L B F U ∧ ∀ V : Pair d, Solves ν L B F V → V = U

def response (ν : ℝ) (L B : ℝ → ℝ) (F : Spectrum d) : Pair d :=
  (fun k => if k = 0 then 0 else speed ν (L (radius k)) k (F k),
   fun k => if k = 0 then 0 else pressure (B (radius k)) k (F k))

def classicalPair (ν : ℝ) (F : Spectrum d) := response ν (fun r => r^2) id F

lemma response_exact (hν : 0 < ν) (hF : F 0 = 0)
    (h : ∀ r : ℝ, 1 ≤ r → 0 < L r ∧ 0 < B r) :
    Exact ν L B F (response ν L B F) := by
  have he : Solves ν L B F (response ν L B F) := by
    refine ⟨hF,by simp [response],by simp [response],?_⟩
    intro k hk
    obtain ⟨hl,hb⟩ := h _ (radius_lower hk)
    simpa only [response, ite_eq_right hk] using block_solution hk hν hl hb (F k)
  refine ⟨he,?_⟩
  intro V hv
  have eq (k : Freq d) :
      V.1 k = (response ν L B F).1 k ∧ V.2 k = (response ν L B F).2 k := by
    by_cases hk : k = 0
    · subst k
      exact ⟨hv.2.1.trans he.2.1.symm,hv.2.2.1.trans he.2.2.1.symm⟩
    obtain ⟨hl,hb⟩ := h _ (radius_lower hk)
    exact block_unique hk hν hl hb (hv.2.2.2 k hk) (he.2.2.2 k hk)
  exact Prod.ext (funext fun k => (eq k).1) (funext fun k => (eq k).2)

lemma classical_exact (hν : 0 < ν) (hF : F 0 = 0) :
    Exact ν (fun r => r^2) id F (classicalPair ν F) := by
  apply response_exact hν hF
  intro r hr
  have hp := zero_lt_one.trans_le hr
  exact ⟨sq_pos_of_pos hp,hp⟩

def ModeBounds (δ K β : ℝ) (L B : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → Mode δ r (L r) (B r) K β

lemma ModeBounds.exact (h : ModeBounds δ K β L B) (hν : 0 < ν) (hF : F 0 = 0) :
    Exact ν L B F (response ν L B F) :=
  response_exact hν hF fun r hr => ⟨(h r hr).diffusion,(h r hr).gradient⟩

lemma inverse_radius {r : ℝ} (hr : 1 ≤ r) (hη : -1 ≤ η) : 1 / r ≤ r ^ η := by
  simpa only [Real.rpow_neg_one,one_div] using Real.rpow_le_rpow_of_exponent_le hr hη

lemma classical_speed (hν : 0 < ν) (F : Spectrum d) (k : Freq d) :
    magnitude ((classicalPair ν F).1 k) ≤ (1 / ν) * weighted 0 F k := by
  rw [weighted_zero]
  by_cases hk : k = 0
  · simp only [classicalPair, response, ite_eq_left hk]
    have : magnitude (0 : Vec d) = 0 := by simp [magnitude]
    rw [this]
    exact mul_nonneg (by positivity) (mag_nonneg _)
  have hr := radius_lower hk
  have hp : 1 ≤ (radius k)^2 := one_le_pow₀ hr
  simp only [classicalPair, response, ite_eq_right hk]
  exact (speed_norm hk hν (zero_lt_one.trans_le hp) (F k)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (one_div_le_one_div_of_le one_pos hp |>.trans_eq one_div_one) hν.le) (mag_nonneg _))

lemma classical_pressure (hη : -1 ≤ η) (ν : ℝ) (F : Spectrum d) (k : Freq d) :
    ‖(classicalPair ν F).2 k‖ ≤ weighted η F k := by
  by_cases hk : k = 0
  · simpa only [classicalPair,response,ite_eq_left hk,norm_zero] using weighted_nonneg η F k
  have hr := radius_lower hk
  simp only [classicalPair,response,ite_eq_right hk,id]
  exact (pressure_norm hk (zero_lt_one.trans_le hr) (F k)).trans
    (mul_le_mul_of_nonneg_right (inverse_radius hr hη) (mag_nonneg _))

lemma rate_pos (hδ : 0 < δ) (η : ℝ) : 0 < rate δ η := Real.rpow_pos_of_pos hδ _

lemma ModeBounds.speed_difference (h : ModeBounds δ K β L B) (hν : 0 < ν)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hβ : β ∈ Ioo (-1 : ℝ) 1)
    (F : Spectrum d) (k : Freq d) :
    magnitude ((response ν L B F).1 k - (classicalPair ν F).1 k) ≤
      (factor K / ν) * δ^2 * weighted 0 F k := by
  rw [weighted_zero]
  by_cases hk : k = 0
  · simp only [classicalPair,response,ite_eq_left hk,sub_self]
    rw [show magnitude (0 : Vec d) = 0 by simp [magnitude]]
    exact mul_nonneg (mul_nonneg (div_nonneg (factor_nonneg hK) hν.le) (sq_nonneg _))
      (mag_nonneg _)
  have hi := (all_horizons (h _ (radius_lower hk)) hδ hK hβ (le_refl (-β))).1
  simp only [classicalPair,response,ite_eq_right hk]
  apply (speed_error hk hν _ _ (F k)).trans
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right hi hν.le).trans_eq (by ring)) (mag_nonneg _)

lemma ModeBounds.pressure_difference (h : ModeBounds δ K β L B)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hβ : β ∈ Ioo (-1 : ℝ) 1) (hη : -β ≤ η)
    (ν : ℝ) (F : Spectrum d) (k : Freq d) :
    ‖(response ν L B F).2 k - (classicalPair ν F).2 k‖ ≤
      factor K * rate δ η * weighted η F k := by
  by_cases hk : k = 0
  · simp only [classicalPair,response,ite_eq_left hk,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (factor_nonneg hK) (rate_pos hδ _).le)
      (weighted_nonneg _ _ _)
  have hi := (all_horizons (h _ (radius_lower hk)) hδ hK hβ hη).2
  simp only [classicalPair,response,ite_eq_right hk,id]
  apply (pressure_error hk _ _ (F k)).trans
  exact (mul_le_mul_of_nonneg_right hi (mag_nonneg _)).trans_eq (mul_assoc _ _ _)

lemma coeff_add (f g : Signal d) (k : Freq d) :
    coeff (f + g) k = coeff f k + coeff g k := by
  simp only [coeff_inner, inner_add_right]

lemma vector_add (u v : VectorSignal d) :
    vectorCoeff (u + v) = vectorCoeff u + vectorCoeff v := by
  funext k j
  exact coeff_add _ _ k

lemma lift_velocity {U V : Spectrum d} {A : ℝ} (hf : Hs 0 F) (hC : 0 ≤ C)
    (hu : ∀ k, magnitude (U k) ≤ A * weighted 0 F k)
    (he : ∀ k, magnitude (V k - U k) ≤ C * weighted 0 F k) :
    ∃ u v : VectorSignal d, vectorCoeff u = U ∧ vectorCoeff v = V ∧
      vectorNorm (v - u) ≤ C * hsNorm 0 F := by
  obtain ⟨u,hu'⟩ := vector_exists U (majorize hf (fun _ => mag_nonneg _) hu).1
  obtain ⟨e,he'⟩ := vector_exists (V - U) (majorize hf
    (fun k => mag_nonneg (V k - U k)) he).1
  refine ⟨u,e+u,hu',by rw [vector_add,hu',he',sub_add_cancel],?_⟩
  rw [add_sub_cancel_right]
  apply estimate_vector hC hf
  intro k
  rw [he']
  exact he k

lemma lift_pressure {P Q : Freq d → ℂ} (hf : Hs η F) (hC : 0 ≤ C)
    (hp : ∀ k, ‖P k‖ ≤ weighted η F k)
    (he : ∀ k, ‖Q k - P k‖ ≤ C * weighted η F k) :
    ∃ p q : Signal d, coeff p = P ∧ coeff q = Q ∧ ‖q - p‖ ≤ C * hsNorm η F := by
  obtain ⟨p,hp'⟩ := signal_exists P (majorize (C := 1) hf
    (fun k => norm_nonneg (P k)) (fun k => by simpa only [one_mul] using hp k)).1
  obtain ⟨e,he'⟩ := signal_exists (Q - P) (majorize hf
    (fun k => norm_nonneg (Q k - P k)) he).1
  refine ⟨p,e+p,funext hp',?_,?_⟩
  · funext k
    rw [coeff_add,he',hp',Pi.sub_apply,sub_add_cancel]
  · rw [add_sub_cancel_right]
    apply estimate_scalar hC hf
    intro k
    rw [he']
    exact he k

#print axioms response_exact
#print axioms classical_exact
#print axioms ModeBounds.speed_difference
#print axioms ModeBounds.pressure_difference
#print axioms lift_velocity
#print axioms lift_pressure

end NonLocalLib.Application.N9.LocalLimit
