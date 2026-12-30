module

public import NonLocalLib.Application.H5NoiseJointMesh
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, completion of the finite-grid isometry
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
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

omit [CompleteSpace H] in
theorem v_integrable (hl : LipschitzNoise ν π b σ q C)
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q)))
    (hR : 0 < R) (r : ℝ≥0) (m : ℕ) (Z : Path X) :
    Integrable (fun s => noiseCost π ν σ q (radial R (preJump r Z s))
      (radial R (startStep r m Z s))) unitSpan := by
  have h := (radial_continuous (X:=X) hR).measurable
  exact integrated_pair (h.comp (preJump_time r Z)) (h.comp (startStep_time r m Z))
    (fun _ => radial_bound hR _) (fun _ => radial_bound hR _) hl hc

omit [CompleteSpace H] in
theorem expected_v_integrable (hl : LipschitzNoise ν π b σ q C)
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q)))
    (hR : 0 < R) (hY : Measurable Y) (r : ℝ≥0) (m : ℕ) :
    Integrable (fun ω => stepCost π ν σ q R r m (Y ω)) μ := by
  have h := (radial_continuous (X:=X) hR).measurable
  have hv := hc.measurable.comp ((h.comp (measurable_preJump r)).prodMk
    (h.comp (measurable_startStep r m)))
  have hg : Measurable (stepCost π ν σ q R r m) :=
    (hv.stronglyMeasurable.integral_prod_right' (ν:=unitSpan)).measurable
  refine ((integrable_gap (μ:=μ) hY hR r m).const_mul C).mono'
    (hg.comp hY).aestronglyMeasurable ?_
  filter_upwards with ω
  have h₀ : 0 ≤ stepCost π ν σ q R r m (Y ω) :=
    integral_nonneg fun _ => noiseCost_nonneg _ _
  rw [Real.norm_of_nonneg h₀]
  exact stepCost_le hl hR r m _

omit [CompleteSpace H] in
theorem expected_v_limit (hl : LipschitzNoise ν π b σ q C)
    (hR : 0 < R) (hY : Measurable Y) (r : ℝ≥0) :
    Tendsto (fun m => (r:ℝ) * ∫ ω, stepCost π ν σ q R r m (Y ω) ∂μ) atTop (𝓝 0) := by
  have ht := (mean_gap_limit (μ:=μ) hY hR r).const_mul ((r:ℝ)*C)
  rw [mul_zero] at ht
  refine squeeze_zero ?_ (expected_stepCost_le hl hY hR r) ht
  intro m
  exact mul_nonneg r.2 (integral_nonneg fun _ => integral_nonneg fun _ => noiseCost_nonneg _ _)

/-- A pairwise squared-distance limit with vanishing diagonal error
suffices. A common far-out term avoids any uniformity assumption on
the convergence with one index fixed. -/
theorem cauchy_from_cost {E : Type*} [MetricSpace E] {s : ℕ → E} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ m, Tendsto (fun N => dist (s N) (s m)^2) atTop (𝓝 (b m))) :
    CauchySeq s := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.eventually_lt_const (show (0:ℝ) < (ε/2)^2 by positivity))
  refine ⟨N,fun i hi j hj => ?_⟩
  obtain ⟨l,hl,hl'⟩ := (((hp i).eventually_lt_const (hN i hi)).and
    ((hp j).eventually_lt_const (hN j hj))).exists
  have h1 : dist (s l) (s i) < ε/2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hl
  have h2 : dist (s l) (s j) < ε/2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hl'
  rw [dist_comm] at h1
  exact (dist_triangle _ _ _).trans_lt (by linarith only [h1,h2])

#print axioms v_integrable
#print axioms expected_v_integrable
#print axioms expected_v_limit
#print axioms cauchy_from_cost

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
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q)))
    (h₁ : Continuous (singleCost π ν σ q))

include hl e hv h₁

theorem SharedGrids.sample_sq (hR : 0 < R) (hm : 0 < m) :
    MemLp (centeredStep (G.grid m hm) π R m) 2 μ :=
  ((simple_cells (G.grid m hm) ((G.grid m hm).frozenSteps hR) hl e hv h₁).regular m).2

def SharedGrids.pack (hR : 0 < R) (m : ℕ) (hm : 0 < m) : Lp H 2 μ :=
  (G.sample_sq (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR hm).toLp (centeredStep (G.grid m hm) π R m)

theorem SharedGrids.pack_meas (hR : 0 < R) (hm : 0 < m) :
    AEStronglyMeasurable[G.history r] (G.pack (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR m hm) μ := by
  have h : (G.grid m hm).ℱ m = G.history r := by
    rw [G.times m hm _ le_rfl, knot, div_self (by positivity : (m:ℝ) ≠ 0),
      Real.toNNReal_one, mul_one]
  have hs : StronglyMeasurable[(G.grid m hm).ℱ m] (centeredStep (G.grid m hm) π R m) :=
    ((simple_cells (G.grid m hm) ((G.grid m hm).frozenSteps hR) hl e hv h₁).regular m).1
  rw [h] at hs
  exact ⟨_,hs,(G.sample_sq (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR hm).coeFn_toLp⟩

include hc
theorem SharedGrids.pack_dist [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hR : 0 < R) (hm : 0 < m) (hN : 0 < N) :
    dist (G.pack (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR m hm) (G.pack (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR N hN) ^ 2 =
      (r:ℝ) * ∫ ω, gridGap π ν σ q R r m N (Y ω) ∂μ := by
  rw [dist_eq_norm, pack, pack, mean_square_sub]
  exact G.gap_eq (hl:=hl) (e:=e) (hv:=hv) (hc:=hc) hm hN hR

#print axioms SharedGrids.sample_sq
#print axioms SharedGrids.pack_meas
#print axioms SharedGrids.pack_dist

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
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q)))
    (h₁ : Continuous (singleCost π ν σ q))

include hl hc

omit [CompleteSpace H] in
theorem grid_gap_strong (hR : 0 < R) (r : ℝ≥0) (m N : ℕ) :
    Measurable (gridGap π ν σ q R r m N) ∧
    ∀ Z, ‖gridGap π ν σ q R r m N Z‖ ≤ C*(2*R)^2 := by
  have h₀ := (radial_continuous (X:=X) hR).measurable
  constructor
  · have ha := hc.measurable.comp
      ((h₀.comp (measurable_startStep r m)).prodMk (h₀.comp (measurable_startStep r N)))
    exact (ha.stronglyMeasurable.integral_prod_right' (ν:=unitSpan)).measurable
  intro Z
  refine (norm_integral_le_of_norm_le (integrable_const (μ:=unitSpan) (C*(2*R)^2))
    (Eventually.of_forall fun s =>
      cost_bound (π:=π) hl (radial_bound hR (startStep r m Z s))
        (radial_bound hR (startStep r N Z s)))).trans_eq ?_
  simp [unitSpan, Real.volume_real_Ioc]

omit [CompleteSpace H] in
theorem grid_gap_tends (hR : 0 < R) (r : ℝ≥0) (m : ℕ) (Z : Path X) :
    Tendsto (fun N => gridGap π ν σ q R r N m Z) atTop
      (𝓝 (stepCost π ν σ q R r m Z)) := by
  have ha := (radial_continuous (X:=X) hR).measurable
  unfold gridGap stepCost
  refine tendsto_integral_of_dominated_convergence (μ:=unitSpan)
    (f:=fun s => noiseCost π ν σ q (radial R (preJump r Z s)) (radial R (startStep r m Z s)))
    (F:=fun N s => noiseCost π ν σ q (radial R (startStep r N Z s))
      (radial R (startStep r m Z s)))
    (fun _ => C*(2*R)^2) ?_ (integrable_const _) ?_ ?_
  · intro N
    exact (hc.measurable.comp ((ha.comp (startStep_time r N Z)).prodMk
      (ha.comp (startStep_time r m Z)))).aestronglyMeasurable
  · exact fun N => Eventually.of_forall fun s => cost_bound hl (radial_bound hR _)
      (radial_bound hR _)
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
  have h : Tendsto (fun N => radial R (startStep r N Z s)) atTop
      (𝓝 (radial R (preJump r Z s))) :=
    (radial_continuous hR).continuousAt.tendsto.comp (startStep_preJump r Z hs.1)
  let y := radial R (startStep r m Z s)
  have hc' : Continuous (fun x => noiseCost π ν σ q x y) :=
    hc.comp (continuous_id.prodMk (continuous_const (y:=y)))
  exact (hc'.tendsto _).comp h

omit [CompleteSpace H] in
theorem grid_gap_expectation (hR : 0 < R) (hY : Measurable Y) (r : ℝ≥0) (m : ℕ) :
    Tendsto (fun N => (r:ℝ) * ∫ ω, gridGap π ν σ q R r N m (Y ω) ∂μ) atTop
      (𝓝 ((r:ℝ) * ∫ ω, stepCost π ν σ q R r m (Y ω) ∂μ)) := by
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
    (F:=fun N ω => gridGap π ν σ q R r N m (Y ω)) (fun _ => C*(2*R)^2) ?_
    (integrable_const _) ?_ (Eventually.of_forall fun _ => grid_gap_tends hl hc hR r m _))
  · exact fun N => ((grid_gap_strong hl hc hR r N m).1.comp hY).aestronglyMeasurable
  · exact fun N => Eventually.of_forall fun _ => (grid_gap_strong hl hc hR r N m).2 _

#print axioms grid_gap_strong
#print axioms grid_gap_tends
#print axioms grid_gap_expectation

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
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q)))
    (h₁ : Continuous (singleCost π ν σ q))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hR : 0 < R) (hY : Measurable Y)

def SharedGrids.vector (j : ℕ) : Lp H 2 μ :=
  G.pack (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR (j+1) (Nat.succ_pos _)

def SharedGrids.integralValue : Lp H 2 μ :=
  limUnder atTop (G.vector (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR)

include hl e hv h₁ hR hY hc
theorem SharedGrids.limit_dist (hm : 0 < m) :
    Tendsto (fun N => dist (G.vector (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR N)
      (G.pack (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR m hm)^2) atTop
      (𝓝 ((r:ℝ) * ∫ ω, stepCost π ν σ q R r m (Y ω) ∂μ)) := by
  have h := (grid_gap_expectation (μ:=μ) hl hc hR hY r m).comp (tendsto_add_atTop_nat 1)
  exact h.congr' (Eventually.of_forall fun N =>
    (G.pack_dist (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR (Nat.succ_pos _) hm).symm)

theorem SharedGrids.converges :
    Tendsto (G.vector (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR) atTop
      (𝓝 (G.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR)) := by
  have hB := (expected_v_limit (μ:=μ) hl hR hY r).comp (tendsto_add_atTop_nat 1)
  have h : CauchySeq (G.vector (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR) := by
    refine cauchy_from_cost hB fun m => ?_
    exact G.limit_dist (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY (Nat.succ_pos m)
  obtain ⟨_,ht⟩ := cauchySeq_tendsto_of_complete h
  unfold SharedGrids.integralValue
  rwa [ht.limUnder_eq]

#print axioms SharedGrids.limit_dist
#print axioms SharedGrids.converges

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
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q)))
    (h₁ : Continuous (singleCost π ν σ q))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hR : 0 < R) (hY : Measurable Y)

include hl e hv h₁ hR hY hc

theorem SharedGrids.integral_meas :
    AEStronglyMeasurable[G.history r] (G.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR) μ := by
  have hs : IsClosed {f : Lp H 2 μ | AEStronglyMeasurable[G.history r] f μ} :=
    isClosed_aestronglyMeasurable (G.history.le r)
  exact hs.mem_of_tendsto (G.converges (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY)
    (Eventually.of_forall fun i => G.pack_meas (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR (Nat.succ_pos i))

theorem SharedGrids.exact_dist (hm : 0 < m) :
    dist (G.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR)
      (G.pack (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR m hm)^2 =
      (r:ℝ) * ∫ ω, stepCost π ν σ q R r m (Y ω) ∂μ := by
  have ht := G.converges (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY
  exact tendsto_nhds_unique ((ht.dist tendsto_const_nhds).pow 2)
    (G.limit_dist (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY hm)

theorem SharedGrids.integral_dist (hm : 0 < m) :
    (∫ ω, ‖(G.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR) ω -
      centeredStep (G.grid m hm) π R m ω‖^2 ∂μ) =
    (r:ℝ) * ∫ ω, stepCost π ν σ q R r m (Y ω) ∂μ := by
  have h := G.exact_dist (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY hm
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [Lp.coeFn_sub (G.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR)
    (G.pack (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR m hm),
    (G.sample_sq (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR hm).coeFn_toLp] with ω he hx
  rw [he, Pi.sub_apply, SharedGrids.pack, hx, real_inner_self_eq_norm_sq]

#print axioms SharedGrids.integral_meas
#print axioms SharedGrids.exact_dist
#print axioms SharedGrids.integral_dist

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {m i k : ℕ}

theorem knot_prefix (r : ℝ≥0) (hi : 0 < i) (k j : ℕ) :
    knot (knot r m i) (i*k) j = knot r (m*k) j := by
  unfold knot
  rw [mul_assoc, ← Real.toNNReal_mul (by positivity)]
  congr 2
  push_cast
  have h : (i:ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm, show (m:ℝ)*(i*k) = i*(m*k) by ring]
  exact mul_div_mul_left _ _ h

theorem last_knot (r : ℝ≥0) (hm : 0 < m) : knot r m m = r := by
  rw [knot, div_self (by positivity : (m:ℝ) ≠ 0), Real.toNNReal_one, mul_one]

theorem refine_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k : ℕ => m*(k+1)-1) atTop atTop := by
  refine tendsto_atTop_mono (f:=id) ?_ tendsto_id
  intro k
  have h := Nat.le_mul_of_pos_left (k+1) hm
  simp only [id]
  omega

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Type*} {u : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

def pastProjection (μ : Measure Ω) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (h : u ≤ mΩ) :
    Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  (lpMeas H ℝ u 2 μ).subtypeL.comp (condExpL2 H ℝ h)

theorem pastProjection_coe (Z : Lp H 2 μ) (h : u ≤ mΩ) :
    ⇑(pastProjection μ H h Z) =ᵐ[μ] μ[⇑Z | u] := by
  have hp := MemLp.condExpL2_ae_eq_condExp (𝕜:=ℝ) h (Lp.memLp Z)
  rw [Lp.toLp_coeFn] at hp
  exact hp

theorem pastProjection_limit (h : u ≤ mΩ) {z t : ℕ → Lp H 2 μ} {Z T : Lp H 2 μ}
    (hz : Tendsto z atTop (𝓝 Z)) (ht : Tendsto t atTop (𝓝 T))
    (he : ∀ n, μ[⇑(z n) | u] =ᵐ[μ] ⇑(t n)) :
    μ[⇑Z | u] =ᵐ[μ] ⇑T := by
  have hc := ((pastProjection μ H h).continuous.tendsto Z).comp hz
  have hp : pastProjection μ H h Z = T := by
    refine tendsto_nhds_unique (hc.congr' ?_) ht
    exact Eventually.of_forall fun n =>
      Lp.ext ((pastProjection_coe (z n) h).trans (he n))
  exact (pastProjection_coe Z h).symm.trans (by rw [hp])

#print axioms knot_prefix
#print axioms last_knot
#print axioms refine_atTop
#print axioms pastProjection_coe
#print axioms pastProjection_limit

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
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    {hm : 0 < m} {hN : 0 < N}

variable (B : SharedGrids μ U ν π v σ q a P (knot r m i) Y)

omit [CompleteSpace H] [IsProbabilityMeasure μ] [ProperSpace X] in
theorem SharedGrids.field_formula (hR : 0 < R) (hm : 0 < m) (hi : i ≤ m) :
    ∀ᵐ ω ∂μ, centeredStep (G.grid m hm) π R i ω =
      ∑ j ∈ Finset.range i, (G.driver (knot r m j) (knot r m (j+1)) (radial R (Y ω (knot r m j))) ω) := by
  filter_upwards [G.field_sum ((G.grid m hm).frozenSteps hR) hi,G.nodes m hm] with ω hq hy
  rw [← stepIntegral_left (G.grid m hm) hR,hq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hh := hy j ((Finset.mem_range.mp hj).le.trans hi)
  simp only [ItoPartition.frozenSteps,hh]

omit [CompleteSpace H] [IsProbabilityMeasure μ] [ProperSpace X] in
theorem same_prefix (hR : 0 < R) (hm : 0 < m) (hip : 0 < i) (hi : i ≤ m) (hk : 0 < k)
    (hB : B.driver = G.driver) :
    centeredStep (G.grid (m*k) (Nat.mul_pos hm hk)) π R (i*k) =ᵐ[μ]
      centeredStep (B.grid (i*k) (Nat.mul_pos hip hk)) π R (i*k) := by
  filter_upwards [G.field_formula hR (Nat.mul_pos hm hk) (Nat.mul_le_mul_right k hi),
    B.field_formula hR (Nat.mul_pos hip hk) le_rfl] with ω h u
  rw [h,u]
  simp only [hB, knot_prefix r hip]

omit [CompleteSpace H] [IsProbabilityMeasure μ] [ProperSpace X] in
theorem zero_mesh (G₀ : SharedGrids μ U ν π v σ q a P 0 Y) (hR : 0 < R) (hm : 0 < m) :
    centeredStep (G₀.grid m hm) π R m =ᵐ[μ] 0 := by
  filter_upwards [G₀.field_formula hR hm le_rfl] with ω h
  rw [h]
  simp [knot,G₀.diagonal]

#print axioms SharedGrids.field_formula
#print axioms same_prefix
#print axioms zero_mesh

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
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q)))
    (h₁ : Continuous (singleCost π ν σ q))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hR : 0 < R) (hY : Measurable Y)

include hl e hv h₁ hR

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem SharedGrids.project_mesh (hm : 0 < m) (hi : i ≤ m) :
    μ[⇑(G.pack (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR m hm) | G.history (knot r m i)] =ᵐ[μ]
      centeredStep (G.grid m hm) π R i := by
  have hz := (simple_cells (G.grid m hm) ((G.grid m hm).frozenSteps hR)
    hl e hv h₁).martingale.condExp_ae_eq hi
  rw [← G.times m hm i hi]
  exact (condExp_congr_ae (G.sample_sq (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR hm).coeFn_toLp).trans hz

include hc hY
theorem SharedGrids.mesh_limit (hm : 0 < m) :
    Tendsto (fun k : ℕ => G.pack (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR (m*(k+1))
      (Nat.mul_pos hm (Nat.succ_pos k))) atTop (𝓝 (G.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR)) := by
  have h := (G.converges (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY).comp (refine_atTop hm)
  refine h.congr' (Eventually.of_forall fun k => ?_)
  dsimp only [Function.comp_apply, vector]
  have h' : 0 < m*(k+1) := Nat.mul_pos hm (Nat.succ_pos k)
  congr 1
  exact Nat.sub_add_cancel h'

theorem SharedGrids.at_zero (G₀ : SharedGrids μ U ν π v σ q a P 0 Y) :
    ⇑(G₀.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR) =ᵐ[μ] 0 := by
  have h := G₀.converges (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY
  have he : G₀.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR = 0 := by
    apply tendsto_nhds_unique h
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    have h1 := (G₀.sample_sq (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR (Nat.succ_pos j)).coeFn_toLp
    exact (Lp.ext ((h1.trans (zero_mesh G₀ hR (Nat.succ_pos j))).trans
      (Lp.coeFn_zero H 2 μ).symm)).symm
  rw [he]
  exact Lp.coeFn_zero H 2 μ

#print axioms SharedGrids.project_mesh
#print axioms SharedGrids.mesh_limit
#print axioms SharedGrids.at_zero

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
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q)))
    (h₁ : Continuous (singleCost π ν σ q))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hR : 0 < R) (hY : Measurable Y)

include hl e hv h₁ hR hc hY

theorem SharedGrids.zero_value (hr : r = 0) :
    ⇑(G.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR) =ᵐ[μ] 0 := by
  subst r
  exact SharedGrids.at_zero (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY G

theorem SharedGrids.initial :
    μ[⇑(G.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR) | G.history 0] =ᵐ[μ] 0 := by
  have h := G.converges (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY
  refine (pastProjection_limit (G.history.le 0) h
    (tendsto_const_nhds (x:=(0 : Lp H 2 μ))) ?_).trans (Lp.coeFn_zero H 2 μ)
  intro k
  have h₀ := G.project_mesh (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR (Nat.succ_pos k) (Nat.zero_le _)
  simp only [knot, Nat.cast_zero, zero_div, Real.toNNReal_zero, mul_zero] at h₀
  refine h₀.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero H 2 μ).symm)
  filter_upwards with ω
  simp [centeredStep]

/-- The construction at an intermediate knot is the conditional
expectation of the construction at the final time. -/
theorem SharedGrids.project_value (hm : 0 < m) (hi : i ≤ m)
    (B : SharedGrids μ U ν π v σ q a P (knot r m i) Y)
    (same : B.driver = G.driver) :
    μ[⇑(G.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR) | (G.grid m hm).ℱ i] =ᵐ[μ]
      ⇑(B.integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR) := by
  rw [G.times m hm i hi]
  rcases eq_zero_or_pos i with h₀|hip
  · have ht : knot r m i = 0 := by simp [h₀,knot]
    have he := B.zero_value (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY ht
    refine EventuallyEq.trans ?_ he.symm
    rw [ht]
    exact G.initial (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY
  apply pastProjection_limit (G.history.le (knot r m i))
    (G.mesh_limit (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY hm)
    (B.mesh_limit (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) (hc:=hc) hR hY hip)
  intro k
  have h := G.project_mesh (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR (Nat.mul_pos hm (Nat.succ_pos k))
    (Nat.mul_le_mul_right (k+1) hi)
  rw [same_knot r rfl (Nat.succ_pos k)] at h
  have hs := same_prefix G B hR hm hip hi (Nat.succ_pos k) same
  exact (h.trans hs).trans
    (B.sample_sq (hl:=hl) (e:=e) (hv:=hv) (h₁:=h₁) hR (Nat.mul_pos hip (Nat.succ_pos k))).coeFn_toLp.symm

#print axioms SharedGrids.zero_value
#print axioms SharedGrids.initial
#print axioms SharedGrids.project_value

end NonLocalLib.Application.H5Path
