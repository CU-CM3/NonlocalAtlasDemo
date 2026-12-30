module

public import NonLocalLib.Application.H5ClockTruncated
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Left endpoint approximation of the stochastic integrals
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
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}

/-- All the data refer to the given process or to frozen noise blocks.
In particular there is no joint law with a mesh solution in these data. -/
structure Driving (μ : Measure Ω) (U : Type*) [MeasurableSpace U]
    (π : (X × ℝ) →L[ℝ] H) (W : Frozen X) (P : Measure (Path X))
    (r : ℝ≥0) (m : ℕ) (C : ℝ) where
  u : ℕ → Ω → X × ℝ
  w : ℕ → Ω → U
  k : ℕ → X × ℝ → U → X × ℝ
  ℱ : Filtration ℕ mΩ
  states : ∀ i ≤ m, Measurable[ℱ i] (u i)
  blocks : ∀ i < m, Measurable[ℱ (i+1)] (w i)
  maps : ∀ i < m, Measurable (Function.uncurry (k i))
  fresh : ∀ i < m, ∀ S, MeasurableSet[ℱ i] S → ∀ V, MeasurableSet V →
    μ (S ∩ (w i) ⁻¹' V) = μ S * μ ((w i) ⁻¹' V)
  endpoint : μ.map (u m) = P.map (obs r)
  frozen : ∀ i < m, ∀ x ξ, charFunDual ((μ.map (w i)).map (k i x)) ξ =
    Complex.exp ((((r:ℝ)/m:ℝ):ℂ) * W.symbol x ξ)
  moments : ∀ i < m, BlockMoments π (k i) (μ.map (w i)) (C/m)

variable (D : Driving μ U π W P r m C)

omit [BorelSpace X] [ProperSpace X] [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem Driving.independent {V : Type*} [MeasurableSpace V] {g : Ω → V}
    (hi : i < m) (hg : Measurable[D.ℱ i] g) : IndepFun g (D.w i) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  exact fun S V hS hV => D.fresh i hi _ (hg hS) _ hV

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem Driving.adapted (z : X × ℝ) (δ : ℝ) (hi : i ≤ m) :
    Measurable[D.ℱ i] (chain D.k D.w z i) ∧
    Measurable[D.ℱ i] (correction D.u D.k D.w z δ i) := by
  induction i with
  | zero => exact ⟨measurable_const,measurable_const⟩
  | succ i ih =>
    have him := (Nat.le_succ i).trans hi
    obtain ⟨hv,he⟩ := ih him
    have hu := D.states i him
    have hw := D.blocks i hi
    have hm := D.ℱ.mono (Nat.le_succ i)
    have hv' := hv.mono hm le_rfl
    have ht := (hu.prodMk (hv.prodMk he)).mono hm le_rfl
    constructor
    · exact ((D.maps i hi).comp (hv'.prodMk hw)).add hv'
    exact (adjust_meas (D.maps i hi) δ).comp (ht.prodMk hw)

#print axioms Driving.independent
#print axioms Driving.adapted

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
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}

variable (D : Driving μ U π W P r m C)

omit [CompleteSpace H] in
theorem Driving.chain_law (z : X × ℝ) (hi : i ≤ m) :
    μ.map (chain D.k D.w z i) = W.grid ((r:ℝ)/m) z i := by
  induction i with
  | zero =>
    rw [Frozen.grid,show chain D.k D.w z 0 = fun _ => z from rfl,Measure.map_const]
    simp
  | succ i ih =>
    have him := (Nat.le_succ i).trans hi
    have hv := (D.adapted z 0 him).1
    let b : FreshBlock μ U W ((r:ℝ)/m) (chain D.k D.w z i) (chain D.k D.w z (i+1)) :=
      ⟨D.w i,D.k i,hv.mono (D.ℱ.le i) le_rfl,
       (D.blocks i hi).mono (D.ℱ.le _) le_rfl,D.maps i hi,
       D.independent hi hv,Eventually.of_forall fun _ => rfl,D.frozen i hi⟩
    rw [b.oneStep (by positivity),ih him,Frozen.grid]

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem Driving.chain_meas (z : X × ℝ) : Measurable (chain D.k D.w z m) :=
  (D.adapted z 0 (le_refl m)).1.mono (D.ℱ.le m) le_rfl

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem Driving.error_meas (z : X × ℝ) (δ : ℝ) :
    Measurable (correction D.u D.k D.w z δ m) :=
  (D.adapted z δ (le_refl m)).2.mono (D.ℱ.le m) le_rfl

#print axioms Driving.chain_law
#print axioms Driving.chain_meas
#print axioms Driving.error_meas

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
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}

variable (D : Driving μ U π W P r m C)

def Driving.loss (D : Driving μ U π W P r m C) (z : X × ℝ) (δ : ℝ) (i : ℕ) : ℝ :=
  ∫ p, score π (correction D.u D.k D.w z δ i p) ∂μ

theorem Driving.loss_step (hπ : ∀ v, ‖v‖ ≤ ‖π v‖)
    (hC : 0 ≤ C) (z : X × ℝ) (δ : ℝ) (hi : i < m) :
    D.loss z δ (i+1) + δ^2 ≤ (1+5*C/m)*(D.loss z δ i + δ^2) := by
  obtain ⟨hv,he⟩ := D.adapted z δ hi.le
  have ht := (D.states i hi.le).prodMk (hv.prodMk he)
  have hf := fresh_estimate (D.maps i hi) ((D.blocks i hi).mono (D.ℱ.le _) le_rfl)
    (ht.mono (D.ℱ.le i) le_rfl) (D.independent hi ht)
    (D.moments i hi) hπ (by positivity) δ
  rw [← mul_div_assoc] at hf
  change D.loss z δ (i+1) ≤ (1+5*C/m)*D.loss z δ i + 5*C/m*δ^2 at hf
  linarith

theorem Driving.loss_bound (hπ : ∀ v, ‖v‖ ≤ ‖π v‖)
    (hC : 0 ≤ C) (hm : 0 < m) (z : X × ℝ) (δ : ℝ) :
    D.loss z δ m ≤ δ^2 * Real.exp (5*C) := by
  have h : ∀ i ≤ m, D.loss z δ i + δ^2 ≤ δ^2 * Real.exp (i*(5*C/m)) := by
    intro i hi
    induction i with
    | zero => simp [loss,score,correction]
    | succ i ih =>
      have ha : 1+5*C/m ≤ Real.exp (5*C/m) := by
        simpa [add_comm] using Real.add_one_le_exp (5*C/m)
      refine (D.loss_step hπ hC z δ hi).trans ?_
      rw [Nat.cast_succ,add_mul (i:ℝ) 1,one_mul,Real.exp_add,← mul_assoc (δ^2),
        mul_comm _ (Real.exp (5*C/m))]
      exact (mul_le_mul_of_nonneg_left (ih ((Nat.le_succ i).trans hi))
        (by positivity : 0 ≤ 1+5*C/m)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
  have ht := h m le_rfl
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at ht
  exact (le_add_of_nonneg_right (sq_nonneg δ)).trans ht

#print axioms Driving.loss_step
#print axioms Driving.loss_bound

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
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}

variable (D : Driving μ U π W P r m C)

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem phase_span (g : Phase X) (x y : X × ℝ) : |g x-g y| ≤ 2*‖g‖ :=
  (abs_sub _ _).trans ((add_le_add (phase_le g x) (phase_le g y)).trans_eq (two_mul _).symm)

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [CompleteSpace H] in
theorem observe_score (hπ : ∀ v, ‖v‖ ≤ ‖π v‖) (g : Phase X) (he : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (δ : ℝ) (x y e : X × ℝ), ‖x-y-e‖ ≤ δ →
      |g x - g y| ≤ (ε + R*δ^2) + R*score π e := by
  obtain ⟨R,hR,hr⟩ := phase_error g he
  let K := 2*R + 2*‖g‖
  refine ⟨K,by unfold K; positivity,?_⟩
  intro δ x y e hh
  have hK : 0 ≤ K := by unfold K; positivity
  have ha : 0 ≤ K*δ^2 := by positivity
  by_cases hu : 1 ≤ ‖π e‖^2
  · rw [score,min_eq_left hu,mul_one]
    apply (phase_span _ _ _).trans
    unfold K at *
    linarith
  rw [score,min_eq_right (not_le.mp hu).le]
  apply (hr x y).trans
  have hb := mul_le_mul_of_nonneg_left (near_sq hπ hh) hR
  have hq : 0 ≤ 2*‖g‖*(δ^2+‖π e‖^2) := by positivity
  unfold K
  linarith

omit [CompleteSpace H] [IsProbabilityMeasure μ] [BorelSpace X] [ProperSpace X] in
theorem Driving.score_on (z : X × ℝ) (g : Phase X)
    (hR : 0 ≤ R) (he : 0 < ε)
    (hr : ∀ (δ : ℝ) (x y e : X × ℝ), ‖x-y-e‖ ≤ δ →
      |g x - g y| ≤ (ε + R*δ^2) + R*score π e)
    {s : Set Ω} (ha : ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m,
      ‖residual D.u D.k D.w z i p‖ ≤ δ) :
    ∀ᵐ p ∂μ, ‖g (D.u m p)-g (chain D.k D.w z m p)‖ ≤
      (ε + R*δ^2) + R*score π (correction D.u D.k D.w z δ m p) +
        s.indicator (fun _ => 2*‖g‖) p := by
  filter_upwards [ha] with p hp
  rw [Real.norm_eq_abs]
  by_cases h : p ∈ s
  · rw [indicator_of_mem h]
    apply (phase_span _ _ _).trans
    exact le_add_of_nonneg_left (add_nonneg (by positivity)
      (mul_nonneg hR (score_bounds _ _).1))
  rw [indicator_of_notMem h,add_zero]
  apply hr
  rw [corrected_gap _ _ _ _ _ (hp h)]
  exact hp h m le_rfl

#print axioms phase_span
#print axioms observe_score
#print axioms Driving.score_on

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
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}

variable (D : Driving μ U π W P r m C)

theorem Driving.bias (z : X × ℝ) (g : Phase X)
    (hπ : ∀ v, ‖v‖ ≤ ‖π v‖) (hC : 0 ≤ C) (hm : 0 < m)
    (hR : 0 ≤ R) (he : 0 < ε)
    (hr : ∀ (δ : ℝ) (x y e : X × ℝ), ‖x-y-e‖ ≤ δ →
      |g x - g y| ≤ (ε + R*δ^2) + R*score π e)
    {s : Set Ω} (hs : MeasurableSet s) (ha : ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m,
      ‖residual D.u D.k D.w z i p‖ ≤ δ) :
    |(∫ y, g y ∂P.map (obs r)) - ∫ y, g y ∂W.grid ((r:ℝ)/m) z m| ≤
    (ε + R*δ^2) + R*(δ^2 * Real.exp (5*C)) + μ.real s * (2*‖g‖) := by
  let v := chain D.k D.w z m
  let e := correction D.u D.k D.w z δ m
  have hg := (map_continuous g).measurable
  have hu := (D.states m le_rfl).mono (D.ℱ.le m) le_rfl
  have hv := D.chain_meas z
  have h₁ : Integrable (fun p => g (D.u m p)) μ :=
    avg_finite (hg.comp hu) (B:=‖g‖) (fun _ => phase_le g _)
  have h₂ : Integrable (fun p => g (v p)) μ :=
    avg_finite (hg.comp hv) (B:=‖g‖) (fun _ => phase_le g _)
  have h₃ : Integrable (fun p => R * score π (e p)) μ :=
    (avg_finite ((score_meas π).comp (D.error_meas z δ)) (B:=1)
      (fun _ => (abs_of_nonneg (score_bounds _ _).1).le.trans (score_bounds _ _).2)).const_mul _
  have h₄ : Integrable (fun p => ε + R*δ^2 + R * score π (e p)) μ :=
    (integrable_const _).add h₃
  have h₅ : Integrable (s.indicator (fun _ => 2*‖g‖)) μ := (integrable_const _).indicator hs
  have hb := norm_integral_le_of_norm_le (f:=fun p => g (D.u m p) - g (v p))
    (h₄.add h₅) (D.score_on z g hR he hr ha)
  rw [integral_sub h₁ h₂,Real.norm_eq_abs,integral_add' h₄ h₅,
    integral_add (integrable_const _) h₃,integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_indicator hs,setIntegral_const,smul_eq_mul] at hb
  rw [← D.endpoint,← D.chain_law z (le_refl m),
    integral_map hu.aemeasurable hg.aestronglyMeasurable,
    integral_map hv.aemeasurable hg.aestronglyMeasurable]
  exact hb.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (D.loss_bound hπ hC hm z δ) hR)) le_rfl)

#print axioms Driving.bias

end NonLocalLib.Application.H5Path
