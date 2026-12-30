module

public import NonLocalLib.Application.H5NoiseLocalDrivers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, moment control along localized paths
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (D : Driving μ U π W P r m C)

def Driving.stopErr (D : Driving μ U π W P r m C) (z : X × ℝ) (δ : ℝ) :
    ℕ → Ω → X × ℝ
  | 0, _ => 0
  | i+1, p => stopGap π (D.k i) δ 1 (D.u i p) (chain D.k D.w z i p)
      (D.stopErr z δ i p) (D.w i p)

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem Driving.stopErr_meas (z : X × ℝ) (δ : ℝ) (hi : i ≤ m) :
    Measurable[D.ℱ i] (D.stopErr z δ i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have him := (Nat.le_succ i).trans hi
    have hv := (D.adapted z δ him).1
    have ht := ((D.states i him).prodMk (hv.prodMk (ih him))).mono
      (D.ℱ.mono (Nat.le_succ i)) le_rfl
    exact (stopGap_meas π (D.maps i hi) δ 1).comp (ht.prodMk (D.blocks i hi))

def Driving.localLoss (D : Driving μ U π W P r m C) (z : X × ℝ) (δ : ℝ) (i : ℕ) : ℝ :=
  ∫ p, score π (D.stopErr z δ i p) ∂μ

theorem Driving.localLoss_step
    (hC : 0 ≤ C) (z : X × ℝ) (δ : ℝ) (hi : i < m) :
    D.localLoss z δ (i+1) + δ^2 ≤ (1+5*C/m)*(D.localLoss z δ i + δ^2) := by
  have hv := (D.adapted z δ hi.le).1
  have he := D.stopErr_meas z δ hi.le
  have ht := (D.states i hi.le).prodMk (hv.prodMk he)
  have hf := stopped_average (D.maps i hi) ((D.blocks i hi).mono (D.ℱ.le _) le_rfl)
    (ht.mono (D.ℱ.le i) le_rfl) (D.independent hi ht)
    (D.moments i hi) (by positivity) δ 1
  rw [← mul_div_assoc] at hf
  change D.localLoss z δ (i+1) ≤ (1+5*C/m)*D.localLoss z δ i + 5*C/m*δ^2 at hf
  linarith

theorem Driving.localLoss_bound
    (hC : 0 ≤ C) (hm : 0 < m) (z : X × ℝ) (δ : ℝ) :
    D.localLoss z δ m ≤ δ^2 * Real.exp (5*C) := by
  have h : ∀ i ≤ m, D.localLoss z δ i + δ^2 ≤ δ^2 * Real.exp (i*(5*C/m)) := by
    intro i hi
    induction i with
    | zero => simp [localLoss,score,stopErr]
    | succ i ih =>
      have ha : 1+5*C/m ≤ Real.exp (5*C/m) := by
        simpa [add_comm] using Real.add_one_le_exp (5*C/m)
      refine (D.localLoss_step hC z δ hi).trans ?_
      rw [Nat.cast_succ,add_mul (i:ℝ) 1,one_mul,Real.exp_add,← mul_assoc (δ^2),
        mul_comm _ (Real.exp (5*C/m))]
      exact (mul_le_mul_of_nonneg_left (ih ((Nat.le_succ i).trans hi))
        (by positivity : 0 ≤ 1+5*C/m)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
  have ht := h m le_rfl
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at ht
  exact (le_add_of_nonneg_right (sq_nonneg δ)).trans ht

#print axioms Driving.stopErr_meas
#print axioms Driving.localLoss_step
#print axioms Driving.localLoss_bound

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (D : Driving μ U π W P r m C)

variable {W' : Frozen X} {K : ℕ → X × ℝ → U → X × ℝ} {ω : Ω}

structure Driving.Patch (W' : Frozen X) (K : ℕ → X × ℝ → U → X × ℝ) (B : ℝ) : Prop where
  same : ∀ i < m, ∀ x, ‖x‖ ≤ B+2 → K i x = D.k i x
  joint : ∀ i < m, Measurable (Function.uncurry (K i))
  frozen : ∀ i < m, ∀ x ξ, charFunDual ((μ.map (D.w i)).map (K i x)) ξ =
    Complex.exp ((((r:ℝ)/m:ℝ):ℂ) * W'.symbol x ξ)

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem Driving.patched_adapted (hk : D.Patch W' K B) (z : X × ℝ) (hi : i ≤ m) :
    Measurable[D.ℱ i] (chain K D.w z i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hv := (ih ((Nat.le_succ i).trans hi)).mono (D.ℱ.mono (Nat.le_succ i)) le_rfl
    exact ((hk.joint i hi).comp (hv.prodMk (D.blocks i hi))).add hv

omit [CompleteSpace H] in
theorem Driving.patched_law (hk : D.Patch W' K B) (z : X × ℝ) (hi : i ≤ m) :
    μ.map (chain K D.w z i) = W'.grid ((r:ℝ)/m) z i := by
  induction i with
  | zero =>
    rw [Frozen.grid,show chain K D.w z 0 = fun _ => z from rfl,Measure.map_const]
    simp
  | succ i ih =>
    have him := (Nat.le_succ i).trans hi
    have hv := D.patched_adapted hk z him
    let b : FreshBlock μ U W' ((r:ℝ)/m) (chain K D.w z i) (chain K D.w z (i+1)) :=
      ⟨D.w i,K i,hv.mono (D.ℱ.le i) le_rfl,
       (D.blocks i hi).mono (D.ℱ.le _) le_rfl,hk.joint i hi,
       D.independent hi hv,Eventually.of_forall fun _ => rfl,hk.frozen i hi⟩
    rw [b.oneStep (by positivity),ih him,Frozen.grid]

omit [IsProbabilityMeasure μ] [CompleteSpace H] [ProperSpace X] in
theorem Driving.make_patch (W' : Frozen X) (B : ℝ)
    (ha : ∀ x, ‖x‖ ≤ B+2 → W.symbol x = W'.symbol x)
    (K : ℕ → X × ℝ → U → X × ℝ)
    (hm : ∀ i < m, Measurable (Function.uncurry (K i)))
    (hf : ∀ i < m, ∀ x ξ, charFunDual ((μ.map (D.w i)).map (K i x)) ξ =
      Complex.exp ((((r:ℝ)/m:ℝ):ℂ) * W'.symbol x ξ)) :
    ∃ K', D.Patch W' K' B := by
  classical
  let K' := fun i x w => if ‖x‖ ≤ B+2 then D.k i x w else K i x w
  refine ⟨K',fun _ _ _ hx => funext fun _ => ite_eq_left hx,?_,?_⟩
  · intro i hi
    have hh : MeasurableSet {y : (X × ℝ) × U | ‖y.1‖ ≤ B+2} :=
      measurableSet_le measurable_fst.norm measurable_const
    exact Measurable.ite hh (D.maps i hi) (hm i hi)
  intro i hi x ξ
  by_cases hx : ‖x‖ ≤ B+2
  · rw [show K' i x = D.k i x from funext fun _ => ite_eq_left hx,D.frozen i hi,ha x hx]
  rw [show K' i x = K i x from funext fun _ => ite_eq_right hx]
  exact hf i hi x ξ

#print axioms Driving.patched_adapted
#print axioms Driving.patched_law
#print axioms Driving.make_patch

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (D : Driving μ U π W P r m C)

variable {W' : Frozen X} {K : ℕ → X × ℝ → U → X × ℝ} {ω : Ω}

omit [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem Driving.stop_inside (hi : i ≤ m) (h : ‖π (D.stopErr z δ m ω)‖ ≤ 1) :
    ‖π (D.stopErr z δ i ω)‖ ≤ 1 := by
  induction hi using Nat.decreasingInduction with
  | self => exact h
  | of_succ i hi ih =>
    by_contra h'
    rw [stopErr,stopGap,ite_eq_right (fun hh => h' hh.2)] at ih
    exact h' ih

omit [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem Driving.path_match (hπ : ∀ u, ‖u‖ ≤ ‖π u‖)
    (hK : ∀ i < m, ∀ x, ‖x‖ ≤ B+2 → K i x = D.k i x)
    (he : ‖π (D.stopErr z δ m ω)‖ ≤ 1)
    (ha : ∀ i ≤ m, ‖D.u i ω‖ ≤ B ∧ ‖residual D.u D.k D.w z i ω‖ ≤ δ)
    (hd : δ ≤ 1) (hi : i ≤ m) :
    D.u i ω - chain D.k D.w z i ω - D.stopErr z δ i ω = residual D.u D.k D.w z i ω ∧
      chain K D.w z i ω = chain D.k D.w z i ω := by
  induction i with
  | zero => simp [stopErr,chain,residual]
  | succ i ih =>
    have him := (Nat.le_succ i).trans hi
    obtain ⟨h₁,h₂⟩ := ih him
    have hh := D.stop_inside him he
    have hx : ‖D.u i ω - chain D.k D.w z i ω‖ ≤ ‖π (D.stopErr z δ i ω)‖ + δ := by
      apply (norm_le_norm_sub_add _ (D.stopErr z δ i ω)).trans
      rw [h₁,add_comm]
      exact add_le_add (hπ _) (ha _ him).2
    have hy : ‖chain D.k D.w z i ω‖ ≤ B+2 := by
      refine (norm_le_norm_sub_add _ (D.u i ω)).trans ?_
      rw [norm_sub_rev]
      linarith only [hx,hh,(ha _ him).1,hd]
    constructor
    · rw [stopErr,stopGap,ite_eq_left ⟨hx,hh⟩,chain,residual,Finset.sum_range_succ]
      have hv : D.stopErr z δ i ω =
          D.u i ω - chain D.k D.w z i ω - residual D.u D.k D.w z i ω := by
        rw [← h₁,sub_sub_cancel]
      rw [hv,residual]
      abel
    rw [chain,h₂,hK i hi _ hy,chain]

#print axioms Driving.stop_inside
#print axioms Driving.path_match

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (D : Driving μ U π W P r m C)

variable {W' : Frozen X} {K : ℕ → X × ℝ → U → X × ℝ} {ω : Ω}

omit [IsProbabilityMeasure μ] [CompleteSpace H] [BorelSpace X] [ProperSpace X] in
theorem Driving.patch_score (z : X × ℝ) (g : Phase X)
    (hk : D.Patch W' K B) (hπ : ∀ v, ‖v‖ ≤ ‖π v‖)
    (hd : δ ≤ 1) (hB : 2*‖g‖ ≤ R)
    (hR : 0 ≤ R) (he : 0 < ε)
    (hr : ∀ (δ : ℝ) (x y e : X × ℝ), ‖x-y-e‖ ≤ δ →
      |g x - g y| ≤ (ε + R*δ^2) + R*score π e)
    {s : Set Ω} (ha : ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m,
      ‖D.u i p‖ ≤ B ∧ ‖residual D.u D.k D.w z i p‖ ≤ δ) :
    ∀ᵐ p ∂μ, ‖g (D.u m p)-g (chain K D.w z m p)‖ ≤
      (ε + R*δ^2) + R*score π (D.stopErr z δ m p) +
        s.indicator (fun _ => 2*‖g‖) p := by
  filter_upwards [ha] with p hp
  rw [Real.norm_eq_abs]
  by_cases h : p ∈ s
  · rw [indicator_of_mem h]
    apply (phase_span _ _ _).trans
    exact le_add_of_nonneg_left (add_nonneg (by positivity)
      (mul_nonneg hR (score_bounds _ _).1))
  rw [indicator_of_notMem h,add_zero]
  by_cases hs : ‖π (D.stopErr z δ m p)‖ ≤ 1
  · obtain ⟨h₁,h₂⟩ := D.path_match hπ hk.same hs (hp h) hd le_rfl
    rw [h₂]
    apply hr
    rw [h₁]
    exact (hp h m le_rfl).2
  rw [score,min_eq_left (one_le_pow₀ (le_of_not_ge hs)),mul_one]
  exact (phase_span _ _ _).trans (hB.trans (le_add_of_nonneg_left (by positivity)))

theorem Driving.patch_bias (z : X × ℝ) (g : Phase X)
    (hk : D.Patch W' K B) (hd : δ ≤ 1) (hB : 2*‖g‖ ≤ R)
    (hπ : ∀ v, ‖v‖ ≤ ‖π v‖) (hC : 0 ≤ C) (hm : 0 < m)
    (hR : 0 ≤ R) (he : 0 < ε)
    (hr : ∀ (δ : ℝ) (x y e : X × ℝ), ‖x-y-e‖ ≤ δ →
      |g x - g y| ≤ (ε + R*δ^2) + R*score π e)
    {s : Set Ω} (hs : MeasurableSet s) (ha : ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m,
      ‖D.u i p‖ ≤ B ∧ ‖residual D.u D.k D.w z i p‖ ≤ δ) :
    |(∫ y, g y ∂P.map (obs r)) - ∫ y, g y ∂W'.grid ((r:ℝ)/m) z m| ≤
    (ε + R*δ^2) + R*(δ^2 * Real.exp (5*C)) + μ.real s * (2*‖g‖) := by
  let v := chain K D.w z m
  let e := D.stopErr z δ m
  have hg := (map_continuous g).measurable
  have hu := (D.states m le_rfl).mono (D.ℱ.le m) le_rfl
  have hv := (D.patched_adapted hk z le_rfl).mono (D.ℱ.le _) le_rfl
  have h₁ : Integrable (fun p => g (D.u m p)) μ :=
    avg_finite (hg.comp hu) (B:=‖g‖) (fun _ => phase_le g _)
  have h₂ : Integrable (fun p => g (v p)) μ :=
    avg_finite (hg.comp hv) (B:=‖g‖) (fun _ => phase_le g _)
  have h₃ : Integrable (fun p => R * score π (e p)) μ :=
    (avg_finite ((score_meas π).comp ((D.stopErr_meas z δ le_rfl).mono (D.ℱ.le _) le_rfl)) (B:=1)
      (fun _ => (abs_of_nonneg (score_bounds _ _).1).le.trans (score_bounds _ _).2)).const_mul _
  have h₄ : Integrable (fun p => ε + R*δ^2 + R * score π (e p)) μ :=
    (integrable_const _).add h₃
  have h₅ : Integrable (s.indicator (fun _ => 2*‖g‖)) μ := (integrable_const _).indicator hs
  have hb := norm_integral_le_of_norm_le (f:=fun p => g (D.u m p) - g (v p))
    (h₄.add h₅) (D.patch_score z g hk hπ hd hB hR he hr ha)
  rw [integral_sub h₁ h₂,Real.norm_eq_abs,integral_add' h₄ h₅,
    integral_add (integrable_const _) h₃,integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_indicator hs,setIntegral_const,smul_eq_mul] at hb
  rw [← D.endpoint,← D.patched_law hk z (le_refl m),
    integral_map hu.aemeasurable hg.aestronglyMeasurable,
    integral_map hv.aemeasurable hg.aestronglyMeasurable]
  exact hb.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (D.localLoss_bound hC hm z δ) hR)) le_rfl)

#print axioms Driving.patch_score
#print axioms Driving.patch_bias

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable {W' : Frozen X}

theorem patched_estimate
    (mesh : ∀ m, 0 < m → ItoPartition μ U ν v σ q a P r m)
    (h : LipschitzNoise ν π v σ q C) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) (e : Axes H n)
    (hw : ∀ z ξ, W.symbol z ξ = frozenPart ν (v z) (σ z) (q z) ξ)
    (hY : Measurable Y) (hR : 0 < R)
    (grids : ∀ m hm, Nonempty (BoundedIntegrals (mesh m hm) π Y z (R+2)))
    (patch : ∀ m hm, ∃ k, ((mesh m hm).driving h e hw).Patch W' k R)
    (g : Phase X) (he : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    |(∫ y, g y ∂P.map (obs r)) - ∫ y, g y ∂W'.grid ((r:ℝ)/m) z m| ≤
      ε + 2*a*(r:ℝ)*‖g‖ + μ.real (along Y r R)ᶜ*(4*‖g‖) := by
  let D := meshCoefficient r C
  have hD := mesh_coefficient_nonneg r.2 h.positive
  obtain ⟨B,hB,hr⟩ := observe_score hπ g (half_pos he)
  let M := max B (2*‖g‖)
  have hM : 0 ≤ M := hB.trans (le_max_left _ _)
  let f := fun δ : ℝ => (ε/2+M*δ^2)+M*(δ^2 * Real.exp (5*D)) +
    (μ.real (along Y r R)ᶜ+δ+(a:ℝ)*r+μ.real (along Y r R)ᶜ)*(2*‖g‖)
  have ht : Continuous f := by unfold f; fun_prop
  have hf : f 0 < ε+2*a*(r:ℝ)*‖g‖+μ.real (along Y r R)ᶜ*(4*‖g‖) := by unfold f; linarith
  have hle : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨δ,hδ,hδ',hd⟩ := (eventually_mem_nhdsWithin.and (hle.and
    ((ht.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.eventually (gt_mem_nhds hf)))).exists
  filter_upwards [exit_approximation mesh h hπ hY (show 0 < R+2 by positivity) hδ grids,
    eventually_gt_atTop (0:ℕ)] with m hm hmp
  obtain ⟨s,hs,hq,ha⟩ := hm hmp
  obtain ⟨I⟩ := grids m hmp
  obtain ⟨k,hk⟩ := patch m hmp
  have hle : μ.real (along Y r (R+2))ᶜ ≤ μ.real (along Y r R)ᶜ :=
    measureReal_mono (compl_subset_compl.mpr fun _ hu t ht =>
      (hu t ht).trans (le_add_of_nonneg_right (by norm_num)))
  refine (((mesh m hmp).driving h e hw).patch_bias z g hk hδ'
    (le_max_right _ _) hπ hD hmp hM (half_pos he) ?_ (hs.union (along_meas hY r R).compl) ?_).trans ?_
  · intro δ x y u hu
    exact (hr δ x y u hu).trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (score_bounds _ _).1))
  · filter_upwards [ha,I.nodes] with ω hω hn
    intro hh i hi
    have hy : ω ∈ along Y r R := not_not.mp (fun ho => hh (Or.inr ho))
    refine ⟨?_,hω (fun ho => hh (Or.inl ho)) i hi⟩
    change ‖(mesh m hmp).u i ω‖ ≤ R
    rw [hn i hi]
    exact hy _ (knot_le hi)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((measureReal_union_le _ _).trans (add_le_add (hq.trans (add_le_add
      (add_le_add hle le_rfl) le_rfl)) le_rfl)) (by positivity : 0 ≤ 2*‖g‖))).trans (le_of_lt hd)

#print axioms patched_estimate

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable {N : IntervalNoise μ U ν p} {Z : AdaptedPath N a (L z)}
theorem BallEquation.full_control
    (hc : ∀ y, Governs A y (L y)) (hπ : ∀ y, ‖y‖ ≤ ‖π y‖)
    (e : Axes H n) (hs : BallEquation Z hπ e v σ q z)
    (hw : ∀ x ξ, W.symbol x ξ = frozenPart ν (v x) (σ x) (q x) ξ) :
    ChainControl A W a z := by
  let := e.finite
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  intro r g ε he
  let δ := (ε/2)/(4*‖g‖+1)
  obtain ⟨R,hR,_,hR'⟩ := localization (μ:=μ) Z.measured r
    (show 0 < δ by unfold δ; positivity)
  have hlim : μ.real (along Z.path r R)ᶜ*(4*‖g‖) ≤ ε/2 :=
    (mul_le_mul hR' (le_add_of_nonneg_right zero_le_one) (by positivity)
      (by unfold δ; positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hR₂ : 0 < R+2 := by positivity
  obtain ⟨E,hE⟩ := hs (R+2) hR₂
  let S := E.driver hπ e Z
  obtain ⟨W',hw'⟩ := partition_frozen (fun r => (S.atTime r).grid)
  have hB : OnBalls ν π v σ q := fun R hR => ⟨(hs R hR).choose⟩
  let T := Z.partition (hB.field hπ e N)
    (hB.continuous hπ).1.measurable (hB.continuous hπ).2 r
  have ha (x) (hx : ‖x‖ ≤ R+2) : W'.symbol x = W.symbol x := by
    funext ξ
    obtain ⟨h₁,h₂,h₃⟩ := E.same x hx
    rw [hw,hw',h₁,h₂,h₃]
  have hpatch (m hm) : ∃ k,
      (((S.atTime r).grid m hm).driving E.regular e hw').Patch W k R := by
    refine Driving.make_patch _ _ _ ha (T m hm).k (fun i hi => ((T m hm).noise i hi).jointly) ?_
    intro i hi x ξ
    rw [hw]
    exact ((T m hm).noise i hi).single x ξ
  have hg := patched_estimate (S.atTime r).grid E.regular hπ e hw' Z.measured hR
    (fun m hm => ⟨S.ball_grid E.regular e (π.continuous.comp (E.regular.velocity hπ))
      hR₂ hm hE r⟩) hpatch g (half_pos he)
  rw [integral_map (obs_meas r).aemeasurable (map_continuous g).measurable.aestronglyMeasurable] at hg
  rw [← start_eval hc z r g]
  exact hg.mono fun m hm => hm.trans (by linarith only [hlim])

#print axioms BallEquation.full_control

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable {N : IntervalNoise μ U ν p}
    (hl : LocalNoise ν π v σ q) (hπ : ∀ y, ‖y‖ ≤ ‖π y‖) (e : Axes H n)
    (Z : AdaptedPath N a P)

/-- The raw equation in physical time. Both continuous martingale and
compensated point contributions are included in the single integral. -/
def LocalNoise.physical (z : X × ℝ) : Prop :=
  ∀ r : ℝ≥0, ∀ᵐ ω ∂μ, π (Z.path ω r - z - Z.large r ω) =
      hl.globalIto hπ e Z r ω +
        ∫ t in Ioc (0:ℝ) (r:ℝ), π (v (sample true t.toNNReal (Z.path ω)))

omit [BorelSpace X] [ProperSpace X] [CompleteSpace H] in
theorem ExtensionOn.drift_integral (E : ExtensionOn ν π v σ q R)
    (hR : 0 < R) {Y₀ : Path X} (h : ∀ t ≤ r, ‖Y₀ t‖ ≤ R) :
    (∫ t in Ioc (0:ℝ) (r:ℝ), π (v (sample true t.toNNReal Y₀))) =
      ∫ t in Ioc (0:ℝ) (r:ℝ), physicalDrift π E.drift R Y₀ t := by
  rw [drift_free π v (Z:=Y₀) (r:=r) h hR]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  rw [physicalDrift,physicalDrift,(E.same _ (radial_bound hR _)).1]

theorem LocalNoise.physical_iff :
    hl.physical hπ e Z z ↔ BallEquation Z hπ e v σ q z := by
  let := e.finite
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  constructor
  · intro he R hR
    obtain ⟨E⟩ := hl.balls R hR
    refine ⟨E,fun r => ?_⟩
    filter_upwards [he r,hl.restrict_global hπ e Z E hR r] with ω h hω
    intro hu
    rw [hω hu,E.drift_integral hR (Y₀:=Z.path ω) (r:=r) hu] at h
    exact h
  intro hs r
  choose E hE using hs
  have ha (j : ℕ) := hE ((j:ℝ)+1) (by positivity) r
  have hb (j : ℕ) := hl.restrict_global hπ e Z (E ((j:ℝ)+1) (by positivity)) (by positivity) r
  filter_upwards [ae_all_iff.mpr ha,ae_all_iff.mpr hb] with ω h₁ h₂
  obtain ⟨j,hj⟩ := (hl.fullDriver hπ e Z).radius_exists r ω
  rw [h₂ j hj,(E ((j:ℝ)+1) (by positivity)).drift_integral (by positivity)
    (Y₀:=Z.path ω) (r:=r) hj]
  exact h₁ j hj

attribute [local instance] RealizationSpace.events RealizationSpace.observations
  RealizationSpace.probability

universe us ub

def LocalNoise.represents (P : Measure (Path X)) (z : X × ℝ) (a : ℝ≥0) : Prop :=
  ∃ S : RealizationSpace.{us,ub}, ∃ N : IntervalNoise S.law S.blocks ν p,
    ∃ Y : AdaptedPath N a P, hl.physical hπ e Y z

theorem LocalNoise.to_balls (hs : hl.represents.{us,ub} hπ e P z a) :
    LocallyRepresented.{us,ub} P z a ν v σ q hπ e := by
  obtain ⟨S,N,Y,hY⟩ := hs
  exact ⟨S,N,Y,(hl.physical_iff hπ e Y).mp hY⟩

#print axioms ExtensionOn.drift_integral
#print axioms LocalNoise.physical_iff
#print axioms LocalNoise.to_balls

end NonLocalLib.Application.H5Path
