module

public import Mathlib.Tactic.Abel
public import NonLocalLib.Application.H5ClockNoise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · From integral identities to discrete left sums

Use martingale estimates and the terminal isometry of the stochastic
integrals to control all left sums on a bounded time interval. The
finite-rate term remains uncompensated.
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

def centeredStep (D : ItoPartition μ U ν v σ q a P r m)
    (π : X × ℝ →L[ℝ] H) (R : ℝ) (i : ℕ) (ω : Ω) : H :=
  ∑ j ∈ Finset.range (min i m),
    (π (D.k j (radial R (D.u j ω)) (D.w j ω)) -
      ((r:ℝ)/m) • π (v (radial R (D.u j ω))))

variable {Y : Ω → Path X} {D : ItoPartition μ U ν v σ q a P r m}

omit [IsProbabilityMeasure μ] [BorelSpace X] [ProperSpace X] in
theorem centeredStep_eq (hm : 0 < m) (hi : i ≤ m)
    (hR : 0 < R) {ω : Ω} (hω : ω ∈ along Y r R)
    (hx : ∀ j ≤ m, D.u j ω = Y ω (knot r m j)) (π : X × ℝ →L[ℝ] H) :
    centeredStep D π R i ω =
      π (∑ j ∈ Finset.range i, D.k j (D.u j ω) (D.w j ω)) -
        prefixMean π v R r m i (startStep r m (Y ω)) := by
  rw [centeredStep,min_eq_left hi,step_mean_eq hm,map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := (Finset.mem_range.mp hj).le.trans hi
  rw [hx j hle,radial_inside hR (hω _ (knot_le hle))]

/-- Only finite-grid martingale and isometry properties are used. The
finite-rate sum is left uncompensated and need not be square integrable.
The process is held constant from the last node onward. -/
structure BoundedIntegrals (D : ItoPartition μ U ν v σ q a P r m)
    (π : X × ℝ →L[ℝ] H) (Y : Ω → Path X) (z : X × ℝ) (R : ℝ) where
  exactPart : ℕ → Ω → H
  exactMart : Martingale exactPart D.ℱ μ
  simpleMart : Martingale (centeredStep D π R) D.ℱ μ
  nodes : ∀ᵐ ω ∂μ, ∀ j ≤ m, D.u j ω = Y ω (knot r m j)
  solution : ∀ᵐ ω ∂μ, ω ∈ along Y r R → ∀ j ≤ m,
    π (D.u j ω - z - D.big j ω) =
      exactPart j ω + prefixMean π v R r m j (preJump r (Y ω))
  terminal : Integrable (fun ω => ‖exactPart m ω - centeredStep D π R m ω‖^2) μ
  costs : ∀ᵐ ω ∂μ, Integrable (fun s =>
    noiseCost π ν σ q (radial R (preJump r (Y ω) s))
      (radial R (startStep r m (Y ω) s))) unitSpan
  integrable : Integrable (fun ω => stepCost π ν σ q R r m (Y ω)) μ
  isometry : (∫ ω, ‖exactPart m ω - centeredStep D π R m ω‖^2 ∂μ) =
    (r:ℝ) * (∫ ω, stepCost π ν σ q R r m (Y ω) ∂μ)

#print axioms centeredStep_eq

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

variable {Y : Ω → Path X} {D : ItoPartition μ U ν v σ q a P r m}

variable (I : BoundedIntegrals D π Y z R)

def BoundedIntegrals.gap (I : BoundedIntegrals D π Y z R) : ℕ → Ω → H :=
  I.exactPart - centeredStep D π R

omit [IsProbabilityMeasure μ] [BorelSpace X] [ProperSpace X] in
theorem BoundedIntegrals.mart :
    Martingale I.gap D.ℱ μ := I.exactMart.sub I.simpleMart

omit [IsProbabilityMeasure μ] [BorelSpace X] [ProperSpace X] in
theorem BoundedIntegrals.identity (hm : 0 < m) (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ω ∈ along Y r R → ∀ i ≤ m,
      π (residual D.u D.k D.w z i ω - D.big i ω) =
        I.gap i ω + (prefixMean π v R r m i (preJump r (Y ω)) -
          prefixMean π v R r m i (startStep r m (Y ω))) := by
  filter_upwards [I.nodes,I.solution] with ω hx he
  intro hω i hi
  rw [residual, sub_right_comm, map_sub, he hω i hi, BoundedIntegrals.gap,
    Pi.sub_apply,Pi.sub_apply, centeredStep_eq hm hi hR hω hx]
  abel

omit [IsProbabilityMeasure μ] in
theorem BoundedIntegrals.local_bound (h : LipschitzNoise ν π v σ q C)
    (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) (hm : 0 < m) (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ω ∈ along Y r R → ∀ i ≤ m,
      ‖residual D.u D.k D.w z i ω - D.big i ω‖ ≤
        ‖I.gap i ω‖ + r*C*averageGap R r m (Y ω) := by
  filter_upwards [I.identity hm hR] with ω he
  intro hω i hi
  apply (hπ _).trans
  rw [he hω i hi]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (prefix_gap h hR hi r (Y ω)))

theorem BoundedIntegrals.cross (h : LipschitzNoise ν π v σ q C)
    (hY : Measurable Y) (hR : 0 < R) (hε : 0 < ε) :
    ε^2 * μ.real (crossEvent I.gap m ε) ≤
      r*C*(∫ ω, averageGap R r m (Y ω) ∂μ) := by
  refine (cross_second I.mart hε I.terminal).trans ?_
  change (∫ ω, ‖I.exactPart m ω - centeredStep D π R m ω‖^2 ∂μ) ≤ _
  rw [I.isometry]
  exact expected_stepCost_le h hY hR _ _

#print axioms BoundedIntegrals.mart
#print axioms BoundedIntegrals.identity
#print axioms BoundedIntegrals.local_bound
#print axioms BoundedIntegrals.cross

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

variable {Y : Ω → Path X} {D : ItoPartition μ U ν v σ q a P r m}

def driftRisk (Y : Ω → Path X) (C R : ℝ) (r : ℝ≥0) (m : ℕ) (ε : ℝ) : Set Ω :=
  {ω | ε ≤ r*C*averageGap R r m (Y ω)}

theorem drift_risk (hC : 0 ≤ C) (hY : Measurable Y) (hR : 0 < R) (r : ℝ≥0) (m : ℕ) (ε : ℝ) :
    MeasurableSet (driftRisk Y C R r m ε) ∧ ε*μ.real (driftRisk Y C R r m ε) ≤
      r*C*(∫ ω, averageGap R r m (Y ω) ∂μ) := by
  have hs : MeasurableSet (driftRisk Y C R r m ε) :=
    measurableSet_le measurable_const (measurable_const.mul ((gap_meas hR r m).comp hY))
  refine ⟨hs,?_⟩
  rw [← integral_const_mul]
  exact level_estimate ((integrable_gap hY hR r m).const_mul ((r:ℝ)*C))
    (fun ω => mul_nonneg (mul_nonneg r.2 hC) (gap_range hR r m (Y ω)).1) hs

theorem BoundedIntegrals.uniform_grid (I : BoundedIntegrals D π Y z R)
    (h : LipschitzNoise ν π v σ q C) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (hY : Measurable Y) (hm : 0 < m) (hR : 0 < R) (hδ : 0 < δ)
    (hl : μ.real (along Y r R)ᶜ ≤ δ/3)
    (hn : r*C*(∫ ω, averageGap R r m (Y ω) ∂μ) ≤ (δ/2)^2 * (δ/3))
    (hd : r*C*(∫ ω, averageGap R r m (Y ω) ∂μ) ≤ (δ/2) * (δ/3)) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ.real s ≤ δ ∧
      ∀ᵐ ω ∂μ, ω ∉ s → ∀ i ≤ m, ‖residual D.u D.k D.w z i ω - D.big i ω‖ ≤ δ := by
  have he : 0 < δ/2 := by positivity
  obtain ⟨hdm,hd'⟩ := drift_risk (μ:=μ) h.positive hY hR r m (δ/2)
  have hd'' := le_of_mul_le_mul_left (hd'.trans hd) he
  have hn' := le_of_mul_le_mul_left ((I.cross h hY hR he).trans hn) (sq_pos_of_pos he)
  refine ⟨(along Y r R)ᶜ ∪ (driftRisk Y C R r m (δ/2) ∪ crossEvent I.gap m (δ/2)),
    (along_meas hY r R).compl.union (hdm.union (cross_meas I.mart m _)),?_,?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add hl
      ((measureReal_union_le _ _).trans (add_le_add hd'' hn'))).trans (by linarith))
  filter_upwards [I.local_bound h hπ hm hR] with ω ha
  intro hω i hi
  have hw : ω ∈ along Y r R := not_not.mp fun hu => hω (Or.inl hu)
  have h1 : ‖I.gap i ω‖ < δ/2 :=
    lt_of_not_ge fun hu => hω (Or.inr (Or.inr ⟨i,hi,hu⟩))
  have h2 : (r:ℝ)*C*averageGap R r m (Y ω) < δ/2 :=
    lt_of_not_ge fun hu => hω (Or.inr (Or.inl hu))
  exact (ha hw i hi).trans ((add_le_add h1.le h2.le).trans (by linarith))

#print axioms drift_risk
#print axioms BoundedIntegrals.uniform_grid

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

/-- A càdlàg solution with the finite-grid laws and localized Itô
identities of a Brownian motion and a compensated random measure.
No convergence of simple sums is required here. -/
structure IntegralSolution (μ : Measure Ω) (U : Type*) [MeasurableSpace U] (ν : Measure V)
    (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ)
    (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ) (a : ℝ≥0)
    (z : X × ℝ) (P : Measure (Path X)) where
  path : Ω → Path X
  measurable : Measurable path
  mesh : ∀ r m, 0 < m → ItoPartition μ U ν v σ q a P r m
  integrals : ∀ r m hm R, 0 < R → BoundedIntegrals (mesh r m hm) π path z R

def IntegralSolution.equation (W : IntegralSolution μ U ν π v σ q a z P)
    (h : LipschitzNoise ν π v σ q C) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) :
    ItoEquation μ U ν v σ q a z P where
  mesh := W.mesh
  sums := by
    intro r δ hδ
    obtain ⟨R,hR,_,hl⟩ := localization (μ:=μ) W.measurable r
      (show 0 < δ/3 by positivity)
    have ht : Tendsto (fun m => (r:ℝ)*C*(∫ ω, averageGap R r m (W.path ω) ∂μ))
        atTop (𝓝 0) := by
      simpa using (mean_gap_limit (μ:=μ) W.measurable hR r).const_mul ((r:ℝ)*C)
    have h1 := ht.eventually (ge_mem_nhds (show 0 < (δ/2)^2*(δ/3) by positivity))
    have h2 := ht.eventually (ge_mem_nhds (show 0 < (δ/2)*(δ/3) by positivity))
    filter_upwards [h1,h2] with m hm₁ hm₂
    intro hm
    exact (W.integrals r m hm R hR).uniform_grid h hπ W.measurable hm hR hδ hl hm₁ hm₂

theorem left_sums_from_integrals (W : IntegralSolution μ U ν π v σ q a z P)
    (h : LipschitzNoise ν π v σ q C) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) :
    Nonempty (ItoEquation μ U ν v σ q a z P) := ⟨W.equation h hπ⟩

-- claim: H5-t4-1@1
/-- Conditional version of the two prediction identities. In particular
the Lipschitz bound is imposed on the drift after compensation. -/
theorem predictions_of_isometry [SFinite du]
    (hr : Realizes F ν π v σ q J a C) (hc : Canonical A L)
    (hl : Measurable L) (hs : PointTests A F)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, Nonempty (IntegralSolution μ U ν π v σ q a y (L y)))
    (hm : ∀ s, MeasurableSet s → Measurable fun y => F.K y s)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y))
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK F.K) Z) : Predictions L F.K := by
  refine predictions_of_equation (μ:=μ) (U:=U) hr hc hl hs hπ e ?_ hm hi hj
  intro y
  obtain ⟨W⟩ := hS y
  exact left_sums_from_integrals W hr.lip hπ

#print axioms left_sums_from_integrals
#print axioms predictions_of_isometry

end NonLocalLib.Application.H5Path
