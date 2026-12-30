module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import NonLocalLib.Application.H5ClockSampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Martingale maximal bounds and drift integration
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

variable {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → H}

omit [IsProbabilityMeasure μ] in
theorem sub_norm_process (h : Martingale Z ℱ μ) :
    Submartingale (fun i ω => ‖Z i ω‖) ℱ μ := by
  refine ⟨fun i => (h.stronglyAdapted i).norm,?_,fun i => (h.integrable i).norm⟩
  intro i j hij
  filter_upwards [h.condExp_ae_eq hij, norm_condExp_le (μ:=μ) (m:=ℱ i) (Z j)] with ω hω hh
  rw [hω] at hh
  exact hh

def crossEvent (Z : ℕ → Ω → H) (m : ℕ) (ε : ℝ) : Set Ω :=
  {ω | ∃ i ≤ m, ε ≤ ‖Z i ω‖}

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem cross_meas (h : Martingale Z ℱ μ) (m : ℕ) (ε : ℝ) :
    MeasurableSet (crossEvent Z m ε) := by
  have eq : crossEvent Z m ε = ⋃ i : ℕ, ⋃ _ : i ≤ m, {ω | ε ≤ ‖Z i ω‖} := by
    ext; simp [crossEvent]
  rw [eq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const ((h.stronglyMeasurable i).norm.measurable.mono (ℱ.le _) le_rfl)

theorem cross_first (h : Martingale Z ℱ μ) (m : ℕ) (hε : 0 < ε) :
    ε * μ.real (crossEvent Z m ε) ≤ ∫ ω in crossEvent Z m ε, ‖Z m ω‖ ∂μ := by
  let a : ℝ≥0 := ⟨ε,hε.le⟩
  have b := maximal_ineq (sub_norm_process h) (fun _ _ => norm_nonneg _)
    (ε:=a) m
  have eq : {ω | ε ≤ (Finset.range (m+1)).sup' Finset.nonempty_range_add_one
      (fun i => ‖Z i ω‖)} = crossEvent Z m ε := by
    ext; simp only [mem_ofPred_eq,Finset.le_sup'_iff,Finset.mem_range,Nat.lt_succ_iff,crossEvent]
  rw [← eq]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (integral_nonneg
    fun _ => norm_nonneg _)] at hle
  exact hle

#print axioms sub_norm_process
#print axioms cross_meas
#print axioms cross_first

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

variable {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → H}

theorem cross_second (h : Martingale Z ℱ μ) (hε : 0 < ε)
    (h2 : Integrable (fun ω => ‖Z m ω‖^2) μ) :
    ε^2 * μ.real (crossEvent Z m ε) ≤ ∫ ω, ‖Z m ω‖^2 ∂μ := by
  let S := crossEvent Z m ε
  have he := cross_first h m hε
  have h1 := (h.integrable m).norm
  have hb := integral_mono (μ:=μ.restrict S)
    ((h1.integrableOn).const_mul (2*ε))
    ((integrable_const (ε^2)).add h2.integrableOn)
    (show ∀ ω, 2*ε * ‖Z m ω‖ ≤ ε^2 + ‖Z m ω‖^2 from
      fun ω => by nlinarith [sq_nonneg (ε-‖Z m ω‖)])
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_add (integrable_const _) h2.integrableOn,
    setIntegral_const,smul_eq_mul] at hb
  have hc := setIntegral_le_integral h2
    (Eventually.of_forall (fun _ => sq_nonneg _)) (s:=S)
  change ε * μ.real S ≤ ∫ ω in S, ‖Z m ω‖ ∂μ at he
  change ε^2 * μ.real S ≤ _
  linarith [mul_le_mul_of_nonneg_left he hε.le]

theorem level_estimate {g : Ω → ℝ} (hg : Integrable g μ) (hn : ∀ ω, 0 ≤ g ω)
    (hs : MeasurableSet {ω | ε ≤ g ω}) :
    ε * μ.real {ω | ε ≤ g ω} ≤ ∫ ω, g ω ∂μ := by
  have h := setIntegral_mono_on (integrable_const (μ:=μ) ε).integrableOn
    hg.integrableOn hs (fun _ hω => hω)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h.trans (setIntegral_le_integral hg (Eventually.of_forall hn))

#print axioms cross_second
#print axioms level_estimate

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

def noiseCost (π : X × ℝ →L[ℝ] H) (ν : Measure V)
    (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ)
    (x y : X × ℝ) :=
  (∑ j, ‖π (σ x j - σ y j)‖^2) + ∫ a, ‖π (q x a - q y a)‖^2 ∂ν

def stepCost (π : X × ℝ →L[ℝ] H) (ν : Measure V)
    (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ)
    (R : ℝ) (r : ℝ≥0) (m : ℕ) (Y : Path X) :=
  ∫ s, noiseCost π ν σ q (radial R (preJump r Y s)) (radial R (startStep r m Y s)) ∂unitSpan

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [CompleteSpace H] in
theorem noiseCost_nonneg (x y : X × ℝ) : 0 ≤ noiseCost π ν σ q x y :=
  add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)

omit [CompleteSpace H] in
theorem stepCost_le (h : LipschitzNoise ν π v σ q C)
    (hR : 0 < R) (r : ℝ≥0) (m : ℕ) (Y : Path X) :
    stepCost π ν σ q R r m Y ≤ C * averageGap R r m Y := by
  rw [averageGap,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => noiseCost_nonneg _ _)
    ((integrable_weight hR r m Y).const_mul C) ?_
  filter_upwards with s
  exact (h.energy _ _).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (norm_nonneg _)) h.positive)

omit [CompleteSpace H] in
theorem expected_stepCost_le (h : LipschitzNoise ν π v σ q C)
    {Y : Ω → Path X} (hY : Measurable Y) (hR : 0 < R) (r : ℝ≥0) (m : ℕ) :
    (r:ℝ) * (∫ ω, stepCost π ν σ q R r m (Y ω) ∂μ) ≤
      r * C * (∫ ω, averageGap R r m (Y ω) ∂μ) := by
  rw [mul_assoc,← integral_const_mul C]
  apply mul_le_mul_of_nonneg_left _ r.2
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    integral_nonneg (fun _ => noiseCost_nonneg _ _)) ((integrable_gap hY hR r m).const_mul C)
    (Eventually.of_forall fun ω => stepCost_le h hR r m (Y ω))

#print axioms noiseCost_nonneg
#print axioms stepCost_le
#print axioms expected_stepCost_le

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

def prefixCell (m i : ℕ) := Ioc (0:ℝ) ((i:ℝ)/m)

theorem prefixCell_sub (hi : i ≤ m) : prefixCell m i ⊆ Ioc (0:ℝ) 1 := by
  apply Ioc_subset_Ioc le_rfl
  rcases eq_or_ne m 0 with h|h
  · simp [h]
  exact div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)

def prefixMean (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ)
    (R : ℝ) (r : ℝ≥0) (m i : ℕ) (B : ℝ → X × ℝ) : H :=
  (r:ℝ) • ∫ s in prefixCell m i, π (v (radial R (B s)))

omit [CompleteSpace H] [BorelSpace X] [ProperSpace X] in
theorem projected_continuous (h : LipschitzNoise ν π v σ q C) :
    Continuous (fun x => π (v x)) := by
  have hx : LipschitzWith ⟨C,h.positive⟩ (fun x => π (v x)) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    rw [← map_sub]
    exact h.drift _ _
  exact hx.continuous

omit [CompleteSpace H] in
theorem prefix_integrable (h : LipschitzNoise ν π v σ q C)
    (hR : 0 < R) (m i : ℕ) {B : ℝ → X × ℝ} (hB : Measurable B) :
    IntegrableOn (fun s => π (v (radial R (B s)))) (prefixCell m i) := by
  have hmeas := ((projected_continuous h).comp
    (radial_continuous hR)).comp_stronglyMeasurable hB.stronglyMeasurable
  unfold prefixCell
  refine (integrable_const (C*R+‖π (v 0)‖)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with s
  have hstep := h.drift (radial R (B s)) 0
  rw [map_sub,sub_zero] at hstep
  exact (norm_le_norm_sub_add _ (π (v 0))).trans
    (add_le_add_left (hstep.trans (mul_le_mul_of_nonneg_left (radial_bound hR _) h.positive)) _)

omit [CompleteSpace H] [ProperSpace X] [BorelSpace X] in
theorem drift_le_weight (h : LipschitzNoise ν π v σ q C)
    (R : ℝ) (r : ℝ≥0) (m : ℕ) (Y : Path X) (s : ℝ) :
    ‖π (v (radial R (preJump r Y s))) - π (v (radial R (startStep r m Y s)))‖ ≤
      C * weightError R r m Y s := by
  rw [← map_sub]
  exact (h.drift _ _).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) h.positive)

#print axioms prefixCell_sub
#print axioms projected_continuous
#print axioms prefix_integrable
#print axioms drift_le_weight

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

omit [NormedSpace ℝ X] in
theorem preJump_time (r : ℝ≥0) (Y : Path X) : Measurable (preJump r Y) :=
  (sample_meas true).comp
    (show Measurable (fun s : ℝ => (r*s.toNNReal,Y)) from
      (measurable_const.mul measurable_id.real_toNNReal).prodMk measurable_const)

omit [NormedSpace ℝ X] [ProperSpace X] [BorelSpace X] in
theorem startStep_time (r : ℝ≥0) (m : ℕ) (Y : Path X) :
    Measurable (startStep r m Y) :=
  (show Measurable (fun i : ℕ => Y (knot r m i)) from Measurable.of_discrete).comp
    (measurable_leftIndex m)

omit [CompleteSpace H] in
theorem prefix_gap (h : LipschitzNoise ν π v σ q C)
    (hR : 0 < R) (hi : i ≤ m) (r : ℝ≥0) (Y : Path X) :
    ‖prefixMean π v R r m i (preJump r Y) - prefixMean π v R r m i (startStep r m Y)‖ ≤
      r * C * averageGap R r m Y := by
  have ht := integrable_weight hR r m Y
  have ht' : IntegrableOn (weightError R r m Y) (Ioc 0 1) := ht
  have hn := setIntegral_mono_set ht'
    (Eventually.of_forall fun s => (weight_range hR r m Y s).1)
    (Eventually.of_forall (show ∀ s, s ∈ prefixCell m i → s ∈ Ioc (0:ℝ) 1 from
      fun _ hs => prefixCell_sub hi hs))
  rw [prefixMean,prefixMean,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg r),
    ← integral_sub (prefix_integrable h hR m i (preJump_time r Y))
      (prefix_integrable h hR m i (startStep_time r m Y)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ r.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn h.positive)
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((ht'.mono_set (prefixCell_sub hi)).const_mul C)
    (Eventually.of_forall (fun s => drift_le_weight h R r m Y s))

#print axioms preJump_time
#print axioms startStep_time
#print axioms prefix_gap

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

def blockCell (m i : ℕ) := Ioc ((i:ℝ)/m) (((i:ℝ)+1)/m)

theorem leftIndex_on_block (hm : 0 < m) (hs : s ∈ blockCell m i) :
    leftIndex m s = i := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : i < ⌈(m:ℝ)*s⌉₊ := by
    rw [Nat.lt_ceil,mul_comm]
    exact (div_lt_iff₀ h).mp hs.1
  have h₂ : ⌈(m:ℝ)*s⌉₊ ≤ i+1 := by
    rw [Nat.ceil_le,mul_comm,Nat.cast_add,Nat.cast_one]
    exact (le_div_iff₀ h).mp hs.2
  unfold leftIndex
  omega

theorem block_len (m i : ℕ) : volume.real (blockCell m i) = 1/(m:ℝ) := by
  rw [blockCell,Real.volume_real_Ioc,← sub_div,add_sub_cancel_left,max_eq_left (by positivity)]

theorem prefix_plus_cell (m i : ℕ) :
    prefixCell m i ∪ blockCell m i = prefixCell m (i+1) := by
  unfold prefixCell blockCell
  rw [Nat.cast_add,Nat.cast_one]
  exact Ioc_union_Ioc_eq_Ioc (by positivity)
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem prefix_disjoint (m i : ℕ) : Disjoint (prefixCell m i) (blockCell m i) :=
  Set.disjoint_left.mpr fun _ h h' => (not_lt_of_ge h.2) h'.1

theorem step_average (hm : 0 < m) (G : ℕ → H) (i : ℕ) :
    (∫ s in prefixCell m i, G (leftIndex m s)) =
    ∑ j ∈ Finset.range i, (1/(m:ℝ)) • G j := by
  have hblock (j : ℕ) : EqOn (fun s => G (leftIndex m s)) (fun _ => G j) (blockCell m j) :=
    fun _ hs => congrArg G (leftIndex_on_block hm hs)
  have hb (j : ℕ) : IntegrableOn (fun s => G (leftIndex m s)) (blockCell m j) := by
    exact (show IntegrableOn (fun _ => G j) (blockCell m j) by
      unfold blockCell; exact integrable_const _).congr_fun (hblock j).symm measurableSet_Ioc
  have hi (l : ℕ) : IntegrableOn (fun s => G (leftIndex m s)) (prefixCell m l) := by
    induction l with
    | zero => simp [prefixCell]
    | succ l ih =>
      rw [← prefix_plus_cell]
      exact ih.union (hb _)
  induction i with
  | zero => simp [prefixCell]
  | succ j ih =>
    rw [← prefix_plus_cell,setIntegral_union (prefix_disjoint m j) measurableSet_Ioc
      (hi j) (hb j),ih,Finset.sum_range_succ,
      setIntegral_congr_fun (s:=blockCell m j) measurableSet_Ioc (hblock j),setIntegral_const,block_len]

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem step_mean_eq (hm : 0 < m) (π : X × ℝ →L[ℝ] H)
    (v : X × ℝ → X × ℝ) (R : ℝ) (r : ℝ≥0) (Y : Path X) (i : ℕ) :
    prefixMean π v R r m i (startStep r m Y) =
      ∑ j ∈ Finset.range i, ((r:ℝ)/m) • π (v (radial R (Y (knot r m j)))) := by
  unfold prefixMean startStep
  rw [step_average hm (fun j => π (v (radial R (Y (knot r m j))))) i,Finset.smul_sum]
  simp only [smul_smul,mul_one_div]

#print axioms leftIndex_on_block
#print axioms block_len
#print axioms prefix_plus_cell
#print axioms prefix_disjoint
#print axioms step_average
#print axioms step_mean_eq

end NonLocalLib.Application.H5Path
