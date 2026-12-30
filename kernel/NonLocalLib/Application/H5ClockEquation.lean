module

public import NonLocalLib.Application.H5ClockPair
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · A stochastic equation criterion for (4.1) and (4.2)

A sufficient condition for the two conditional prediction formulas in
Theorem 4.1. The hypotheses below include a stochastic representation
with regularity of the compensated coefficients. Establishing this
interpretation from the coefficients listed in the paper is a separate question.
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

def adjusted (F : Coefficients X d) (ν : Measure V)
    (q : X × ℝ → V → X × ℝ) (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0)
    (z : X × ℝ) :=
  correctedDrift F.box (ν.map (q z)) (J z) a (F.velocity z.1)

/-- The triplet in the spatial box convention and that in the driving
noise convention. The Lipschitz bound concerns the coefficients in
the stochastic equation, including its compensated drift. -/
structure Realizes (F : Coefficients X d) (ν : Measure V)
    (π : (X × ℝ) →L[ℝ] H) (v : X × ℝ → X × ℝ)
    (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ)
    (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) (C : ℝ) : Prop where
  box : BoxCut F.box
  law : ∀ z, IsProbabilityMeasure (J z)
  images : ∀ z, Away (F.K z.1) (ν.map (q z)) (J z) a
  drift : v = adjusted F ν q J a
  covariance : ∀ z ξ, ((varForm (σ z) ξ/2:ℝ):ℂ) = F.diffusion z.1 ξ
  lip : LipschitzNoise ν π v σ q C

omit [CompleteSpace H] in
theorem Realizes.split (D : Realizes F ν π v σ q J a C)
    (hw : ∀ z ξ, W.symbol z ξ = frozenPart ν (v z) (σ z) (q z) ξ) :
    LevySplit F W (fun z => ν.map (q z)) J a := by
  refine ⟨D.box,D.law,D.images,?_,?_⟩
  · intro z
    exact (integrable_map_measure (by fun_prop)
      (D.lip.measurable z).aemeasurable).mpr (D.lip.square z)
  intro z ξ
  rw [hw,frozenPart,D.drift,adjusted,D.covariance,
    integral_map (D.lip.measurable z).aemeasurable]
  exact (show Continuous (expRemainder ξ) by unfold expRemainder; fun_prop).aestronglyMeasurable

#print axioms Realizes.split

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

/-- The realized stochastic equation sampled at the grid points. A
finite-rate, uncompensated jump term is allowed without a moment bound. -/
structure ItoPartition (μ : Measure Ω) (U : Type*) [MeasurableSpace U] (ν : Measure V)
    (v : X × ℝ → X × ℝ) (σ : X × ℝ → Fin p → X × ℝ)
    (q : X × ℝ → V → X × ℝ) (a : ℝ≥0)
    (P : Measure (Path X)) (r : ℝ≥0) (m : ℕ) where
  u : ℕ → Ω → X × ℝ
  w : ℕ → Ω → U
  k : ℕ → X × ℝ → U → X × ℝ
  ℱ : Filtration ℕ mΩ
  states : ∀ i ≤ m, Measurable[ℱ i] (u i)
  blocks : ∀ i < m, Measurable[ℱ (i+1)] (w i)
  fresh : ∀ i < m, ∀ S, MeasurableSet[ℱ i] S → ∀ B, MeasurableSet B →
    μ (S ∩ (w i) ⁻¹' B) = μ S * μ ((w i) ⁻¹' B)
  endpoint : μ.map (u m) = P.map (obs r)
  noise : ∀ i < m, CommonNoise (μ.map (w i)) ν (k i) v σ q ((r:ℝ)/m)
  N : Ω → ℕ
  big : ℕ → Ω → X × ℝ
  measurable : Measurable N
  poisson : μ.map N = poissonMeasure (a*r)
  none : ∀ᵐ p ∂μ, N p = 0 → ∀ i ≤ m, big i p = 0

/-- On the given solution, the stochastic integral is taken as the
limit in probability of adapted left sums, uniformly at the mesh
points. This definition makes no use of a transition law of an Euler
approximation. -/
structure ItoEquation (μ : Measure Ω) (U : Type*) [MeasurableSpace U] (ν : Measure V)
    (v : X × ℝ → X × ℝ) (σ : X × ℝ → Fin p → X × ℝ)
    (q : X × ℝ → V → X × ℝ) (a : ℝ≥0) (z : X × ℝ) (P : Measure (Path X)) where
  mesh : ∀ r m, 0 < m → ItoPartition μ U ν v σ q a P r m
  sums : ∀ r : ℝ≥0, ∀ δ > 0, ∀ᶠ m : ℕ in atTop, ∀ hm : 0 < m,
    let D := mesh r m hm
    ∃ s : Set Ω, MeasurableSet s ∧ μ.real s ≤ δ ∧
      ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m, ‖residual D.u D.k D.w z i p - D.big i p‖ ≤ δ

variable (D : ItoPartition μ U ν v σ q a P r m)

omit [ProperSpace X] [BorelSpace X] in
theorem ItoPartition.law (hi : i < m) :
    IsProbabilityMeasure (μ.map (D.w i)) :=
  (Measure.isProbabilityMeasure_map_iff
    ((D.blocks i hi).mono (D.ℱ.le _) le_rfl).aemeasurable).mpr inferInstance

def ItoPartition.driving
    (D : ItoPartition μ U ν v σ q a P r m)
    (h : LipschitzNoise ν π v σ q C) (e : Axes H n)
    (hw : ∀ z ξ, W.symbol z ξ = frozenPart ν (v z) (σ z) (q z) ξ) :
    Driving μ U π W P r m (meshCoefficient r C) where
  u := D.u
  w := D.w
  k := D.k
  ℱ := D.ℱ
  states := D.states
  blocks := D.blocks
  fresh := D.fresh
  endpoint := D.endpoint
  maps := fun i hi => (D.noise i hi).jointly
  frozen := fun i hi x ξ => by rw [hw]; exact (D.noise i hi).single x ξ
  moments := fun i hi => by
    have := D.law hi
    exact ((D.noise i hi).paired h e (by positivity)).block r.2 h.positive (by omega)

#print axioms ItoPartition.law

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

theorem ItoEquation.frozen (D : ItoEquation μ U ν v σ q a z P) :
    ∃ W : Frozen X, ∀ z ξ, W.symbol z ξ = frozenPart ν (v z) (σ z) (q z) ξ := by
  let p := fun t : ℝ => D.mesh t.toNNReal 1 (by decide)
  let k := fun t => (p t).k 0
  let ρ := fun t => μ.map ((p t).w 0)
  have hp (t) : IsProbabilityMeasure (ρ t) := (p t).law (by decide)
  have hn (t) : CommonNoise (ρ t) ν (k t) v σ q ((t.toNNReal : ℝ)/1) := by
    simpa only [Nat.cast_one] using (p t).noise 0 (by decide)
  let step := fun t x => (ρ t).map (fun w => k t x w+x)
  have hm (t x) : Measurable (fun w => k t x w+x) := ((hn t).eval x).add_const x
  have hs (t) : Measurable (step t) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have he (x) : step t x B = ρ t ((fun w => k t x w+x) ⁻¹' B) :=
      Measure.map_apply (hm t x) hB
    simp_rw [he]
    have hj : Measurable (fun p : (X × ℝ) × U => k t p.1 p.2 + p.1) :=
      (hn t).jointly.add measurable_fst
    exact measurable_measure_prodMk_left (ν:=ρ t) (hj hB)
  have hl (t) (ht : 0 ≤ t) (x : X × ℝ) (ξ : StrongDual ℝ (X × ℝ)) :
      charFunDual (step t x) ξ = Complex.exp ((ξ x : ℂ)*Complex.I) *
        Complex.exp ((t:ℂ)*frozenPart ν (v x) (σ x) (q x) ξ) := by
    have hh := (hn t).single x ξ
    rw [Real.coe_toNNReal _ ht,div_one] at hh
    change charFunDual ((ρ t).map ((fun y => y+x) ∘ k t x)) ξ = _
    rw [← Measure.map_map (show Measurable (fun y => y+x) from measurable_id.add_const x) ((hn t).eval x),
      charFunDual_map_add_const,hh,mul_comm]
  exact ⟨⟨step,fun t _ => hs t,
    fun t _ x => (Measure.isProbabilityMeasure_map_iff (hm t x).aemeasurable).mpr (hp t),
    fun x => frozenPart ν (v x) (σ x) (q x),hl⟩,fun _ _ => rfl⟩

theorem ItoEquation.left (D : ItoEquation μ U ν v σ q a z P)
    (h : LipschitzNoise ν π v σ q C) (e : Axes H n)
    (hw : ∀ z ξ, W.symbol z ξ = frozenPart ν (v z) (σ z) (q z) ξ) :
    LeftSums μ U π W a z P := by
  intro r
  refine ⟨meshCoefficient r C,mesh_coefficient_nonneg r.2 h.positive,?_⟩
  intro δ hδ
  filter_upwards [D.sums r δ hδ,eventually_gt_atTop (0:ℕ)] with m h₁ hm
  let p := D.mesh r m hm
  obtain ⟨s,hs,hq,hr⟩ := h₁ hm
  exact ⟨p.driving h e hw,p.N,p.big,s,p.measurable,p.poisson,p.none,hs,hq,hr⟩

#print axioms ItoEquation.frozen
#print axioms ItoEquation.left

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

/-- The test formula is pointwise. In the SDE realization, only the
drift and Gaussian and compensated mark amplitudes have Lipschitz
bounds. The finite-rate amplitude is unrestricted. -/
theorem Realizes.additive (hr : Realizes F ν π v σ q J a C)
    (hc : ∀ y, Governs A y (L y)) (hs : PointTests A F)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, Nonempty (ItoEquation μ U ν v σ q a y (L y)))
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y)) : Additive A := by
  obtain ⟨D⟩ := hS (0,0)
  obtain ⟨W,hw⟩ := D.frozen
  have h := (hr.split hw).joint hi
  have hp (y) : LeftSums μ U π W a y (L y) := by
    obtain ⟨p⟩ := hS y
    exact p.left hr.lip e hw
  apply hs.additive hc (C:=8*a) (by positivity)
  intro c t ht g
  exact h.bound_of_sums hc hπ hp ⟨t,ht.le⟩ c g

-- claim: H5-t4-1@1
/-- The transition formulas at admissible states. The interpretation
of the stochastic equation, including its drift after compensation,
is recorded explicitly in `Realizes` and `ItoEquation`. -/
theorem predictions_of_equation [SFinite du]
    (hr : Realizes F ν π v σ q J a C) (hc : Canonical A L)
    (hl : Measurable L) (hs : PointTests A F)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, Nonempty (ItoEquation μ U ν v σ q a y (L y)))
    (hm : ∀ s, MeasurableSet s → Measurable fun y => F.K y s)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y))
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK F.K) Z) : Predictions L F.K :=
  predictions_of_additive hc (hr.additive hc.laws hs hπ e hS hi)
    (clock_jumps hc hl hm hi hj)

#print axioms Realizes.additive
#print axioms predictions_of_equation

end NonLocalLib.Application.H5Path
