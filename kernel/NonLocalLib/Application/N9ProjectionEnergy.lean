module

public import NonLocalLib.Application.N9ProjectionShell
public import NonLocalLib.Application.N9ProjectionRates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Uniform energy and pressure estimates

Du and Tian, arXiv:1805.08261v2 (2019), Theorem 7, (3.14)–(3.16), pp. 9–11,
and Theorem 14, (4.1)–(4.2), p. 14.
https://arxiv.org/pdf/1805.08261v2

The velocity uses the energy space with symbol λ and its dual with
reciprocal symbol. The pressure is reconstructed in physical L² on
the normalized torus. Constants are uniform for 0 < δ ≤ 1.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology

local instance energyHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {d : ℕ} {δ β ν η K C : ℝ} {L B ω w : ℝ → ℝ} {F : Spectrum d}

def energyWeight (L : ℝ → ℝ) (U : Spectrum d) (k : Freq d) : ℝ :=
  L (radius k) * magnitude (U k)^2

def dualWeight (L : ℝ → ℝ) (F : Spectrum d) (k : Freq d) : ℝ :=
  magnitude (F k)^2 / L (radius k)

def energyNorm (L : ℝ → ℝ) (U : Spectrum d) := Real.sqrt (∑' k, energyWeight L U k)
def dualNorm (L : ℝ → ℝ) (F : Spectrum d) := Real.sqrt (∑' k, dualWeight L F k)

lemma dual_finite (H : Data d ω w β) (hδ : 0 < δ) (hs : δ ≤ 1)
    (hF : F 0 = 0) (hf : Hs 0 F) :
    Summable (dualWeight (laplace d ω δ) F) ∧
      ∀ k, 0 ≤ dualWeight (laplace d ω δ) F k := by
  obtain ⟨K,hK,h⟩ := H.zeroth_order
  obtain ⟨M,_,hm⟩ := H.uniform
  have hb (k : Freq d) : 0 ≤ dualWeight (laplace d ω δ) F k ∧
      dualWeight (laplace d ω δ) F k ≤ K * weighted 0 F k ^ 2 := by
    rw [dualWeight, weighted_zero]
    by_cases hk : k = 0
    · simp [hk,hF,magnitude]
    have hl := (hm δ _ hδ (radius_lower hk)).diffusion
    have he := h δ _ hδ hs (radius_lower hk)
    rw [mul_zero,Real.rpow_zero] at he
    refine ⟨div_nonneg (sq_nonneg _) hl.le, (div_le_iff₀ hl).mpr ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (magnitude (F k)))]
  exact ⟨(Summable.mul_left K hf).of_nonneg_of_le (fun k => (hb k).1) (fun k => (hb k).2),
    fun k => (hb k).1⟩

lemma mode_energy (h : ModeBounds δ K β L B) (hν : 0 < ν) (hF : F 0 = 0)
    (k : Freq d) :
    0 ≤ energyWeight L (response ν L B F).1 k ∧
    energyWeight L (response ν L B F).1 k ≤ (1/ν)^2 * dualWeight L F k := by
  rw [energyWeight,dualWeight]
  by_cases hk : k = 0
  · simp [response, hk, hF, magnitude]
  have hl := (h _ (radius_lower hk)).diffusion
  simp only [response,ite_eq_right hk]
  refine ⟨mul_nonneg hl.le (sq_nonneg _), ?_⟩
  have hb := pow_le_pow_left₀ (mag_nonneg _) (speed_norm hk hν hl (F k)) 2
  refine (mul_le_mul_of_nonneg_left hb hl.le).trans_eq ?_
  field_simp

lemma energy_estimate (h : ModeBounds δ K β L B) (hν : 0 < ν)
    (hF : F 0 = 0) (hf : Summable (dualWeight L F)) (hn : ∀ k, 0 ≤ dualWeight L F k) :
    Summable (energyWeight L (response ν L B F).1) ∧
    energyNorm L (response ν L B F).1 ≤ (1/ν) * dualNorm L F := by
  have hh := mode_energy h hν hF
  have hs := hf.mul_left ((1/ν)^2)
  have ht := hs.of_nonneg_of_le (fun k => (hh k).1) (fun k => (hh k).2)
  refine ⟨ht, le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))⟩
  rw [energyNorm, Real.sq_sqrt (tsum_nonneg fun k => (hh k).1), mul_pow, dualNorm,
    Real.sq_sqrt (tsum_nonneg hn)]
  exact (ht.tsum_le_tsum (fun k => (hh k).2) hs).trans_eq (tsum_mul_left)

lemma pressure_estimate {p q : Signal d} (hβ : β ∈ Ioo (-1 : ℝ) 1)
    (hδ : 0 < δ) (hs : δ ≤ 1) (hC : 0 < C)
    (hf : Hs (-β) F) (ep : coeff p = (classicalPair ν F).2)
    (he : ‖q-p‖ ≤ C * rate δ (-β) * hsNorm (-β) F) :
    ‖q‖ ≤ (1+C) * hsNorm (-β) F := by
  have hp : ‖p‖ ≤ 1 * hsNorm (-β) F := by
    refine estimate_scalar zero_le_one hf ?_
    intro k
    rw [one_mul, ep]
    exact classical_pressure (by linarith [hβ.2]) _ _ _
  have ht : rate δ (-β) ≤ 1 := by
    unfold rate
    apply Real.rpow_le_one hδ.le hs
    exact le_min (by norm_num) (by linarith [hβ.2])
  have hx := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le ht)
    (show 0 ≤ hsNorm (-β) F from Real.sqrt_nonneg _)
  have hn := norm_add_le (q-p) p
  rw [sub_add_cancel] at hn
  linarith

-- claim: N9-result-1@2
/-- Theorems 7 and 14 on their common data space. In the periodic
Fourier formulation, one obtains a unique solution with the energy
and L² pressure estimates, together with both local-limit bounds.
The velocity estimate uses the dual energy norm. All constants are
independent of every horizon in (0,1] and of the load. -/
theorem wellPosedLimit (H : Data d ω w β) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : VectorSignal d,
      vectorCoeff f 0 = 0 → Hs (-β) (vectorCoeff f) →
      ∃ u v : VectorSignal d, ∃ p q : Signal d,
        Exact ν (fun r => r^2) id (vectorCoeff f) (vectorCoeff u,coeff p) ∧
        Exact ν (laplace d ω δ) (gradient d w δ) (vectorCoeff f) (vectorCoeff v,coeff q) ∧
        Summable (dualWeight (laplace d ω δ) (vectorCoeff f)) ∧
        Summable (energyWeight (laplace d ω δ) (vectorCoeff v)) ∧
        energyNorm (laplace d ω δ) (vectorCoeff v) ≤
          (1/ν) * dualNorm (laplace d ω δ) (vectorCoeff f) ∧
        ‖q‖ ≤ (1+C) * hsNorm (-β) (vectorCoeff f) ∧
        vectorNorm (v-u) ≤ C * δ^2 * vectorNorm f ∧
        ‖q-p‖ ≤ C * rate δ (-β) * hsNorm (-β) (vectorCoeff f) := by
  obtain ⟨C,hC,h⟩ := physicalRates H hν
  obtain ⟨K,_,hsym⟩ := H.uniform
  refine ⟨C,hC,?_⟩
  intro δ hδ hs f hF hf
  have hmode : ModeBounds δ K β (laplace d ω δ) (gradient d w δ) :=
    fun r hr => hsym δ r hδ hr
  obtain ⟨U,V,hU,hV,hu,hp⟩ := h δ hδ _ hF
  have hc := (classical_exact hν hF).2 _ hU.1
  have hn := (hmode.exact hν hF).2 _ hV.1
  obtain ⟨u,v,eu,ev,hv⟩ := hu (vector_load f)
  obtain ⟨p,q,ep,eq,hq⟩ := hp (-β) le_rfl hf
  obtain ⟨hd,hd'⟩ := dual_finite H hδ hs hF (vector_load f)
  have henergy := energy_estimate hmode hν hF hd hd'
  have h₀ : (vectorCoeff u,coeff p) = U := Prod.ext eu ep
  have h₁ : (vectorCoeff v,coeff q) = V := Prod.ext ev eq
  refine ⟨u,v,p,q, h₀.symm ▸ hU, h₁.symm ▸ hV, hd, ?_, ?_, ?_, ?_, hq⟩
  · rw [ev, hn]
    exact henergy.1
  · rw [ev, hn]
    exact henergy.2
  · exact pressure_estimate H.exponent hδ hs hC hf (ep.trans (congrArg Prod.snd hc)) hq
  · rwa [hsNorm_vector] at hv

#print axioms dual_finite
#print axioms energy_estimate
#print axioms wellPosedLimit

-- claim: N9-result-1@2
/-- Every family of periodic solutions on the common data space
converges to its classical counterpart as the horizon tends to zero. -/
theorem convergence (H : Data d ω w β) (hν : 0 < ν) (f u : VectorSignal d) (p : Signal d)
    (v : ℝ → VectorSignal d) (q : ℝ → Signal d)
    (hf : Hs (-β) (vectorCoeff f))
    (hU : Solves ν (fun r => r^2) id (vectorCoeff f) (vectorCoeff u,coeff p))
    (hV : ∀ δ ∈ Ioc (0 : ℝ) 1, Solves ν (laplace d ω δ) (gradient d w δ)
      (vectorCoeff f) (vectorCoeff (v δ),coeff (q δ))) :
    Tendsto (fun δ => vectorNorm (v δ - u)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ => ‖q δ - p‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := wellPosedLimit H hν
  have hb : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      vectorNorm (v δ-u) ≤ C * δ^2 * vectorNorm f ∧
      ‖q δ-p‖ ≤ C * rate δ (-β) * hsNorm (-β) (vectorCoeff f) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hδ
    obtain ⟨a,b,r,s,ha,hb,_,_,_,_,he,hp⟩ := h δ hδ.1 hδ.2 f hU.1 hf
    have ex := ha.2 _ hU
    have ey := hb.2 _ (hV δ hδ)
    have hu : u = a := vector_ext (congrArg Prod.fst ex)
    have hv : v δ = b := vector_ext (congrArg Prod.fst ey)
    have hr : p = r := coeff_ext (congrFun (congrArg Prod.snd ex))
    have hs : q δ = s := coeff_ext (congrFun (congrArg Prod.snd ey))
    rw [hu,hv,hr,hs]
    exact ⟨he,hp⟩
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (hb.mono fun _ t => t.1) ?_
    have hc : Continuous (fun δ : ℝ => C * δ^2 * vectorNorm f) :=
      (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  · refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hb.mono fun _ t => t.2) ?_
    have he : 0 < min 2 (1 + -β) := lt_min (by norm_num) (by linarith [H.exponent.2])
    have hc : Continuous (fun δ : ℝ => C * rate δ (-β) * hsNorm (-β) (vectorCoeff f)) :=
      (continuous_const.mul (Real.continuous_rpow_const he.le)).mul continuous_const
    simpa only [rate,Real.zero_rpow he.ne',mul_zero,zero_mul] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

#print axioms convergence

end NonLocalLib.Application.N9.LocalLimit
