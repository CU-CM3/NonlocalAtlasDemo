module

public import NonLocalLib.Application.H5ClockOffsets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · A comparison walk sharing the actual clock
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
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {T : E →L[ℝ] H} {k : E → U → E}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {η : ℝ}

def stopGap (T : E →L[ℝ] H) (k : E → U → E) (δ η : ℝ) (x y g : E) (w : U) : E :=
  if ‖x-y‖ ≤ ‖T g‖+δ ∧ ‖T g‖ ≤ η then g + (k x w - k y w) else g

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem BlockMoments.stopped (h : BlockMoments T k ρ C)
    (hC : 0 ≤ C) (δ η : ℝ) (x y g : E) :
    (∫ w, score T (stopGap T k δ η x y g w) ∂ρ) ≤
      (1+5*C)*score T g + 5*C*δ^2 := by
  have hδ : 0 ≤ 5*C*δ^2 := by positivity
  by_cases hm : 1 ≤ ‖T g‖^2
  · have hu := (le_abs_self _).trans (avg_bound (μ:=ρ)
      (g:=fun w => score T (stopGap T k δ η x y g w)) (B:=1) (fun w =>
        (abs_of_nonneg (score_bounds _ _).1).le.trans (score_bounds _ _).2))
    rw [score,min_eq_left hm]
    linarith
  rw [score,min_eq_right (not_le.mp hm).le]
  by_cases hh : ‖x-y‖ ≤ ‖T g‖+δ ∧ ‖T g‖ ≤ η
  · simp only [stopGap,ite_eq_left hh,score,map_add]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      le_min zero_le_one (sq_nonneg _)) (shift_sq_int (h.square x y) (T g))
      (Eventually.of_forall fun _ => min_le_right ..)).trans ?_
    apply shift_sq_control (h.square x y) hC (h.mean x y) (h.bound x y)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh.1 2,sq_nonneg (‖T g‖-δ)]
  simp only [stopGap,ite_eq_right hh,score,min_eq_right (not_le.mp hm).le,
    integral_const,probReal_univ,one_smul]
  nlinarith only [hδ,mul_nonneg hC (sq_nonneg ‖T g‖)]

omit [CompleteSpace H] in
theorem stopGap_meas (T : E →L[ℝ] H) (hk : Measurable (Function.uncurry k)) (δ η : ℝ) :
    Measurable (fun p : (E × E × E) × U =>
      stopGap T k δ η p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let x : (E × E × E) × U → E := fun p => p.1.1
  let y : (E × E × E) × U → E := fun p => p.1.2.1
  let g : (E × E × E) × U → E := fun p => p.1.2.2
  have hx : Measurable x := measurable_fst.fst
  have hy : Measurable y := measurable_fst.snd.fst
  have hg : Measurable g := measurable_fst.snd.snd
  have ht := (T.continuous.norm.measurable.comp hg)
  exact Measurable.ite ((measurableSet_le (hx.sub hy).norm (ht.add_const δ)).inter
    (measurableSet_le ht measurable_const))
    (hg.add ((hk.comp (hx.prodMk measurable_snd)).sub (hk.comp (hy.prodMk measurable_snd)))) hg

#print axioms BlockMoments.stopped
#print axioms stopGap_meas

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
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {k : X × ℝ → U → X × ℝ} {w : Ω → U} {v₀ v₁ e₀ : Ω → X × ℝ}

theorem stopped_average (hk : Measurable (Function.uncurry k)) (hw : Measurable w)
    (ht : Measurable (fun p => (v₀ p,v₁ p,e₀ p)))
    (hi : IndepFun (fun p => (v₀ p,v₁ p,e₀ p)) w μ)
    (h : BlockMoments π k (μ.map w) C)
    (hC : 0 ≤ C) (δ η : ℝ) :
    (∫ p, score π (stopGap π k δ η (v₀ p) (v₁ p) (e₀ p) (w p)) ∂μ) ≤
      (1+5*C)*(∫ p, score π (e₀ p) ∂μ) + 5*C*δ^2 := by
  have : IsProbabilityMeasure (μ.map w) :=
    (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr inferInstance
  let b := fun x : (X × ℝ) × (X × ℝ) × (X × ℝ) => (1+5*C)*score π x.2.2 + 5*C*δ^2
  have hb : Measurable b := ((measurable_const.mul
    ((score_meas π).comp measurable_snd.snd)).add measurable_const)
  have : IsProbabilityMeasure (μ.map (fun p => (v₀ p,v₁ p,e₀ p))) :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have ha := average_fresh ht hw hi ((score_meas π).comp (stopGap_meas π hk δ η)) hb
    (fun _ => score_bounds π _) ((score_int π C measurable_snd.snd).add (integrable_const _))
    (fun y => h.stopped hC δ η y.1 y.2.1 y.2.2)
  apply ha.trans_eq
  dsimp only [b]
  rw [integral_add (score_int π C ht.snd.snd) (integrable_const _), integral_const_mul,
    integral_const,probReal_univ,one_smul]

/-- Read the predicted position and the actual, pre-increment clock. -/
def sameTime (x y : X × ℝ) : X × ℝ := (y.1,x.2)

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem gap_in_space (x y : X × ℝ) : ‖x - sameTime x y‖ = ‖x.1-y.1‖ := by
  simp [Prod.norm_def,sameTime]

def matched (u : ℕ → Ω → X × ℝ) (K : ℕ → X × ℝ → U → X × ℝ) (w : ℕ → Ω → U)
    (z : X × ℝ) : ℕ → Ω → X × ℝ
  | 0, _ => z
  | i+1, ω => K i (sameTime (u i ω) (matched u K w z i ω)) (w i ω) + matched u K w z i ω

def neutral (h : ℝ) (l : X × ℝ → ℝ) (k : X × ℝ → U → X × ℝ) (x : X × ℝ) (w : U) :=
  k x w - h • ((0,l x) : X × ℝ)

theorem neutral_meas {l : X × ℝ → ℝ} (hl : Continuous l)
    (hk : Measurable (Function.uncurry k)) (h : ℝ) :
    Measurable (Function.uncurry (neutral h l k)) :=
  hk.sub (show Measurable (fun p : (X × ℝ) × U => h • ((0,l p.1) : X × ℝ)) by fun_prop)

#print axioms stopped_average
#print axioms gap_in_space
#print axioms neutral_meas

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
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {l : X × ℝ → ℝ} {η : ℝ}
variable (D : ItoPartition μ U ν v σ q a P r m)
def ItoPartition.feed (z : X × ℝ) (i : ℕ) (ω : Ω) :=
  sameTime (D.u i ω) (matched D.u D.k D.w z i ω)

def ItoPartition.gap (D : ItoPartition μ U ν v σ q a P r m) (π : X × ℝ →L[ℝ] H) (l : X × ℝ → ℝ) (z : X × ℝ)
    (δ η : ℝ) : ℕ → Ω → X × ℝ
  | 0, _ => 0
  | i+1, ω => stopGap π (neutral ((r:ℝ)/m) l (D.k i)) δ η (D.u i ω) (D.feed z i ω)
      (D.gap π l z δ η i ω) (D.w i ω)

omit [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] in
theorem ItoPartition.independent {Y : Type*} [MeasurableSpace Y] {g : Ω → Y}
    (hi : i < m) (hg : Measurable[D.ℱ i] g) : IndepFun g (D.w i) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  exact fun S V hS hV => D.fresh i hi _ (hg hS) _ hV

omit [IsProbabilityMeasure μ] in
theorem ItoPartition.predicted (z : X × ℝ) (hi : i ≤ m) :
    Measurable[D.ℱ i] (matched D.u D.k D.w z i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have him := (Nat.le_succ i).trans hi
    have hy := ih him
    have hw := D.blocks i hi
    have hm := D.ℱ.mono (Nat.le_succ i)
    have hf := hy.fst.prodMk (D.states i him).snd
    exact ((D.noise i hi).jointly.comp ((hf.mono hm le_rfl).prodMk hw)).add
      (hy.mono hm le_rfl)

omit [IsProbabilityMeasure μ] in
theorem ItoPartition.feed_meas (z : X × ℝ) (hi : i ≤ m) :
    Measurable[D.ℱ i] (D.feed z i) :=
  (D.predicted z hi).fst.prodMk (D.states i hi).snd

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem ItoPartition.gap_meas (π : X × ℝ →L[ℝ] H) (hl : Continuous l)
    (z : X × ℝ) (δ η : ℝ) (hi : i ≤ m) :
    Measurable[D.ℱ i] (D.gap π l z δ η i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have him := (Nat.le_succ i).trans hi
    have hw := D.blocks i hi
    have hm := D.ℱ.mono (Nat.le_succ i)
    have ht := ((D.states i him).prodMk ((D.feed_meas z him).prodMk (ih him))).mono hm le_rfl
    exact (stopGap_meas π (neutral_meas hl (D.noise i hi).jointly ((r:ℝ)/m)) δ η).comp (ht.prodMk hw)

#print axioms ItoPartition.independent
#print axioms ItoPartition.predicted
#print axioms ItoPartition.feed_meas
#print axioms ItoPartition.gap_meas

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
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {l : X × ℝ → ℝ} {k : X × ℝ → U → X × ℝ} {ρ : Measure U}
    [IsProbabilityMeasure ρ] {b : X × ℝ → X × ℝ}

omit [CompleteSpace H] [IsProbabilityMeasure ρ] in
theorem CommonNoise.neutralized (hk : CommonNoise ρ ν k v σ q t)
    (hb : ∀ x, v x = b x + ((0,l x) : X × ℝ))
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n) (ht : 0 ≤ t) :
    PairedNoise ρ ν π (neutral t l k) (fun x => π (b x)) e t C := by
  refine ⟨?_,ht,?_,?_⟩
  · intro x y
    have hm (x) : Measurable (neutral t l k x) := (hk.eval x).sub_const _
    exact π.continuous.comp_stronglyMeasurable (((hm x).sub (hm y)).stronglyMeasurable)
  · intro x y
    rw [← map_sub]
    exact hl.drift x y
  intro x y
  have hp := (hk.coupled x y).pulses ((hk.eval x).sub (hk.eval y)) ht
    ((hl.measurable x).sub (hl.measurable y)) (hl.difference x y) π e (hl.energy x y)
  have he : (fun w => π (neutral t l k x w - neutral t l k y w) -
      t • (π (b x)-π (b y))) = (fun w => π ((k x-k y) w) - t • π (v x-v y)) := by
    funext w
    simp only [neutral,Pi.sub_apply,hb x,hb y,map_sub,map_add,map_smul,smul_sub,smul_add]
    abel
  rw [he]
  exact hp

theorem SpatialData.neutral_blocks (hd : SpatialData F ν π σ q J a C)
    (hk : CommonNoise ρ ν k (adjusted F ν q J a) σ q ((r:ℝ)/m))
    (e : Axes H n) (hm : 0 < m) :
    BlockMoments π (neutral ((r:ℝ)/m) (timeMoment ν q) k) ρ
      (meshCoefficient (r:ℝ) C/m) := by
  have hb (x) : adjusted F ν q J a x = horizontal F ν q J a x + ((0,timeMoment ν q x) : X × ℝ) := by
    rw [horizontal_add]
    simp
  exact (hk.neutralized hb hd.raw e (by positivity)).block r.2 hd.raw.positive hm

#print axioms CommonNoise.neutralized
#print axioms SpatialData.neutral_blocks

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
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {l : X × ℝ → ℝ} {η : ℝ}
variable (D : ItoPartition μ U ν v σ q a P r m)

def ItoPartition.stoppedLoss (π : X × ℝ →L[ℝ] H) (l : X × ℝ → ℝ)
    (z : X × ℝ) (δ η : ℝ) (i : ℕ) :=
  ∫ p, score π (D.gap π l z δ η i p) ∂μ

theorem ItoPartition.stopped_step (hl : Continuous l)
    (hmom : ∀ i < m, BlockMoments π (neutral ((r:ℝ)/m) l (D.k i))
      (μ.map (D.w i)) (C/m))
    (hC : 0 ≤ C) (z : X × ℝ) (δ η : ℝ) (hi : i < m) :
    D.stoppedLoss π l z δ η (i+1) + δ^2 ≤
      (1+5*C/m)*(D.stoppedLoss π l z δ η i + δ^2) := by
  have ht := (D.states i hi.le).prodMk
    ((D.feed_meas z hi.le).prodMk (D.gap_meas π hl z δ η hi.le))
  have hf := stopped_average (neutral_meas hl (D.noise i hi).jointly _)
    ((D.blocks i hi).mono (D.ℱ.le _) le_rfl) (ht.mono (D.ℱ.le i) le_rfl)
    (D.independent hi ht) (hmom i hi) (by positivity) δ η
  rw [← mul_div_assoc] at hf
  change D.stoppedLoss π l z δ η (i+1) ≤
    (1+5*C/m)*D.stoppedLoss π l z δ η i + 5*C/m*δ^2 at hf
  linarith

theorem ItoPartition.terminal_loss (hl : Continuous l)
    (hmom : ∀ i < m, BlockMoments π (neutral ((r:ℝ)/m) l (D.k i))
      (μ.map (D.w i)) (C/m))
    (hC : 0 ≤ C) (hm : 0 < m) (z : X × ℝ) (δ η : ℝ) :
    D.stoppedLoss π l z δ η m ≤ δ^2 * Real.exp (5*C) := by
  have h : ∀ i ≤ m, D.stoppedLoss π l z δ η i + δ^2 ≤ δ^2 * Real.exp (i*(5*C/m)) := by
    intro i hi
    induction i with
    | zero =>
      have he : D.gap π l z δ η 0 = fun _ => 0 := rfl
      simp [stoppedLoss,he,score]
    | succ i ih =>
      have ha : 1+5*C/m ≤ Real.exp (5*C/m) := by
        simpa [add_comm] using Real.add_one_le_exp (5*C/m)
      refine (D.stopped_step hl hmom hC z δ η hi).trans ?_
      rw [Nat.cast_succ,add_mul (i:ℝ) 1,one_mul,Real.exp_add,← mul_assoc (δ^2),
        mul_comm _ (Real.exp (5*C/m))]
      exact (mul_le_mul_of_nonneg_left (ih ((Nat.le_succ i).trans hi))
        (by positivity : 0 ≤ 1+5*C/m)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
  have ht := h m le_rfl
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at ht
  exact (le_add_of_nonneg_right (sq_nonneg δ)).trans ht

#print axioms ItoPartition.stopped_step
#print axioms ItoPartition.terminal_loss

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
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {l : X × ℝ → ℝ} {η : ℝ}
variable (D : ItoPartition μ U ν v σ q a P r m)

variable {ω : Ω}

def ItoPartition.clockBias (l : X × ℝ → ℝ) (z : X × ℝ) (i : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range i, ((r:ℝ)/m) • (((0,l (D.u j ω)) : X × ℝ) - (0,l (D.feed z j ω)))

omit [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem ItoPartition.before_exit (hi : i ≤ m)
    (he : ‖π (D.gap π l z δ η m ω)‖ ≤ η) : ‖π (D.gap π l z δ η i ω)‖ ≤ η := by
  induction hi using Nat.decreasingInduction with
  | self => exact he
  | of_succ i hi ih =>
    by_contra h
    rw [gap,stopGap,ite_eq_right (fun hh => h hh.2)] at ih
    exact h ih

omit [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] in
theorem ItoPartition.bias_first (i : ℕ) :
    (D.clockBias l z i ω).1 = 0 := by
  induction i with
  | zero => simp [clockBias]
  | succ i ih =>
    rw [clockBias,Finset.sum_range_succ,Prod.fst_add]
    rw [clockBias] at ih
    rw [ih]
    simp

omit [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem ItoPartition.error_formula (hπ : ∀ u, ‖u‖ ≤ ‖π u‖)
    (he : ‖π (D.gap π l z δ η m ω)‖ ≤ η)
    (ha : ∀ i ≤ m, ‖residual D.u D.k D.w z i ω‖ ≤ δ) (hi : i ≤ m) :
    D.u i ω - matched D.u D.k D.w z i ω - D.gap π l z δ η i ω =
      residual D.u D.k D.w z i ω + D.clockBias l z i ω := by
  induction i with
  | zero => simp [gap,matched,residual,clockBias]
  | succ i ih =>
    have him := (Nat.le_succ i).trans hi
    have hu := ih him
    have hzero : (D.clockBias l z i ω).1 = 0 := D.bias_first i
    have hs := congrArg Prod.fst hu
    simp only [Prod.fst_sub,Prod.fst_add,hzero,add_zero] at hs
    have hb : ‖D.u i ω - D.feed z i ω‖ ≤ ‖π (D.gap π l z δ η i ω)‖+δ := by
      rw [feed,gap_in_space,← sub_add_cancel ((D.u i ω).1-(matched D.u D.k D.w z i ω).1) (D.gap π l z δ η i ω).1,hs,add_comm]
      exact (norm_add_le _ _).trans (add_le_add ((norm_fst_le _).trans (hπ _))
        ((norm_fst_le _).trans (ha i him)))
    have hh := D.before_exit him he
    have hg : D.gap π l z δ η i ω =
        D.u i ω - matched D.u D.k D.w z i ω -
          (residual D.u D.k D.w z i ω + D.clockBias l z i ω) := by
      rw [← hu,sub_sub_cancel]
    rw [gap,stopGap,ite_eq_left ⟨hb,hh⟩,matched,hg]
    simp only [residual,clockBias,neutral,Finset.sum_range_succ,smul_sub,feed]
    abel

#print axioms ItoPartition.before_exit
#print axioms ItoPartition.bias_first
#print axioms ItoPartition.error_formula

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
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {l : X × ℝ → ℝ} {η : ℝ}
variable (D : ItoPartition μ U ν v σ q a P r m)

variable {ω : Ω}

omit [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem ItoPartition.feed_bound (hπ : ∀ u, ‖u‖ ≤ ‖π u‖)
    (he : ‖π (D.gap π l z δ η m ω)‖ ≤ η)
    (ha : ∀ i ≤ m, ‖residual D.u D.k D.w z i ω‖ ≤ δ) (hi : i ≤ m) :
    ‖D.u i ω - D.feed z i ω‖ ≤ η+δ := by
  have hs := congrArg Prod.fst (D.error_formula hπ he ha hi)
  simp only [Prod.fst_sub,Prod.fst_add,D.bias_first,add_zero] at hs
  rw [feed,gap_in_space,← sub_add_cancel ((D.u i ω).1-(matched D.u D.k D.w z i ω).1)
    (D.gap π l z δ η i ω).1,hs,add_comm]
  exact (norm_add_le _ _).trans (add_le_add
    (((norm_fst_le _).trans (hπ _)).trans (D.before_exit hi he))
    ((norm_fst_le _).trans (ha i hi)))

omit [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem ItoPartition.walk_close (hπ : ∀ u, ‖u‖ ≤ ‖π u‖)
    (he : ‖π (D.gap π l z δ η m ω)‖ ≤ η)
    (ha : ∀ i ≤ m, ‖residual D.u D.k D.w z i ω‖ ≤ δ) (hm : 0 < m)
    (hr : ∀ i ≤ m, ‖D.u i ω‖ ≤ R)
    (hl : ∀ x y, ‖x‖ ≤ R → ‖x-y‖ ≤ η+δ → |l x-l y| ≤ ε) :
    ‖D.u m ω - matched D.u D.k D.w z m ω‖ ≤ δ+(r:ℝ)*ε+η := by
  have hb : ‖D.clockBias l z m ω‖ ≤ (r:ℝ)*ε := by
    unfold clockBias
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (((r:ℝ)/m)*ε) ?_).trans ?_)
    · intro i hi
      have ht := (Finset.mem_range.mp hi).le
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [Prod.norm_def,Real.norm_eq_abs] using
        hl _ _ (hr i ht) (D.feed_bound hπ he ha ht)
    · rw [Finset.card_range,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  rw [← sub_add_cancel (D.u m ω - matched D.u D.k D.w z m ω)
    (D.gap π l z δ η m ω),D.error_formula hπ he ha le_rfl]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (ha m le_rfl) hb)) ((hπ _).trans he))

#print axioms ItoPartition.feed_bound
#print axioms ItoPartition.walk_close

end NonLocalLib.Application.H5Path
