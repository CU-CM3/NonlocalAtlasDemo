module

public import NonLocalLib.Application.H5ClockLocalized
public import NonLocalLib.Application.H5ClockMatched
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Transition laws under continuous clock correction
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

theorem IntegralSolution.clock_approx
    (I : IntegralSolution μ U ν π (adjusted F ν q J a) σ q a z P)
    (hd : SpatialData F ν π σ q J a C) (hl : Continuous (timeMoment ν q))
    (hw : ∀ y ξ, W.symbol y ξ = frozenPart ν (adjusted F ν q J a y) (σ y) (q y) ξ)
    (hj : JointExponent W J a) (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (r : ℝ≥0) (g : Phase X) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, |(∫ y, g y ∂P.map (obs r)) -
      ∫ y, g y ∂W.grid ((r:ℝ)/m) z m| ≤ ε + 6*a*(r:ℝ)*‖g‖ := by
  let K := meshCoefficient (r:ℝ) C
  have hK : 0 ≤ K := by have := hd.raw.positive; unfold K meshCoefficient; positivity
  let γ := ε/(8*(‖g‖+1))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ*(2*‖g‖) < ε/2 := by
    have ht : γ*(8*(‖g‖+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨R,hR⟩ := I.localized hd.raw (hd.drift_continuous hl) hπ r hγ
  obtain ⟨η,hη,hη',ht⟩ := matched_tolerance g hl r R (half_pos he)
  let f := fun δ : ℝ => ε/2 + (2*‖g‖/η^2)*(δ^2 * Real.exp (5*K)) +
    (γ+(δ+(a:ℝ)*r))*(2*‖g‖) + 4*a*(r:ℝ)*‖g‖
  have hc : Continuous f := by unfold f; fun_prop
  have hf : f 0 < ε + 6*a*(r:ℝ)*‖g‖ := by
    unfold f
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
    linarith
  obtain ⟨δ,hδ,hδ',h₀⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hη)).and
      ((hc.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.eventually (gt_mem_nhds hf)))).exists
  filter_upwards [hR δ hδ,eventually_gt_atTop (0:ℕ)] with m h hm
  obtain ⟨D,s,hs,hp,ha⟩ := h
  have hb (i : ℕ) (hi : i < m) : BlockMoments π
      (neutral ((r:ℝ)/m) (timeMoment ν q) (D.k i)) (μ.map (D.w i)) (K/m) := by
    have := D.law hi
    exact hd.neutral_blocks (D.noise i hi) e hm
  have hx := D.walk_bias g hπ hl hb hK hη hη' hδ' hm (half_pos he) ht hs ha
  have hy := D.end_grid hw hj hm g z
  refine (abs_sub_le _ _ _).trans ((add_le_add hx hy).trans (le_trans ?_ (le_of_lt h₀)))
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hp (by positivity))) le_rfl

#print axioms IntegralSolution.clock_approx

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

omit [CompleteSpace H] in
theorem SpatialData.split (D : SpatialData F ν π σ q J a C)
    (hw : ∀ z ξ, W.symbol z ξ = frozenPart ν (adjusted F ν q J a z) (σ z) (q z) ξ) :
    LevySplit F W (fun z => ν.map (q z)) J a := by
  refine ⟨D.box,D.law,D.images,?_,?_⟩
  · intro z
    exact (integrable_map_measure (by fun_prop)
      (D.raw.measurable z).aemeasurable).mpr (D.raw.square z)
  intro z ξ
  rw [hw,frozenPart,adjusted,D.covariance,
    integral_map (D.raw.measurable z).aemeasurable]
  exact (show Continuous (expRemainder ξ) by unfold expRemainder; fun_prop).aestronglyMeasurable

theorem SpatialData.clock_action (hc : ∀ y, Governs A y (L y))
    (D : SpatialData F ν π σ q J a C)
    (hl : Continuous (timeMoment ν q))
    (hw : ∀ y ξ, W.symbol y ξ = frozenPart ν (adjusted F ν q J a y) (σ y) (q y) ξ)
    (hj : JointExponent W J a)
    (h : Nonempty (IntegralSolution μ U ν π (adjusted F ν q J a) σ q a z (L z)))
    (e : Axes H n) (hπ : ∀ v, ‖v‖ ≤ ‖π v‖)
    (r : ℝ≥0) (g : Phase X) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, |A.T r g z - ∫ y, g y ∂W.grid ((r:ℝ)/m) z m| ≤
      ε + 6*a*(r:ℝ)*‖g‖ := by
  obtain ⟨I⟩ := h
  have hh := I.clock_approx D hl hw hj hπ e r g he
  rw [integral_map (obs_meas r).aemeasurable (map_continuous g).measurable.aestronglyMeasurable] at hh
  rw [← start_eval hc z r g]
  exact hh

#print axioms SpatialData.split
#print axioms SpatialData.clock_action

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

theorem SpatialData.bound_of_clock (hd : SpatialData F ν π σ q J a C)
    (hl : Continuous (timeMoment ν q))
    (hw : ∀ y ξ, W.symbol y ξ = frozenPart ν (adjusted F ν q J a y) (σ y) (q y) ξ)
    (e : Axes H n) (h : JointExponent W J a)
    (hc : ∀ y, Governs A y (L y)) (hπ : ∀ v, ‖v‖ ≤ ‖π v‖)
    (hp : ∀ y, Nonempty (IntegralSolution μ U ν π (adjusted F ν q J a) σ q a y (L y)))
    (r : ℝ≥0) (c : ℝ) (g : Phase X) :
    ‖A.T r (translate c g) - translate c (A.T r g)‖ ≤ 16*(a:ℝ)*r*‖g‖ := by
  apply phase_size _ (by positivity)
  intro y
  change |A.T _ _ y - translate c (A.T r g) y| ≤ _
  rw [translate_eval]
  apply le_of_forall_pos_le_add
  intro ε he
  have h₁ := hd.clock_action hc hl hw h (hp y) e hπ r (translate c g) (half_pos he)
  have h₂ := hd.clock_action hc hl hw h (hp (move c y)) e hπ r g (half_pos he)
  obtain ⟨m,hm,h₃,h₄⟩ := ((eventually_gt_atTop (0:ℕ)).and (h₁.and h₂)).exists
  have h₅ := h.fixed_cost r c y m hm (map_continuous g).measurable (norm_nonneg g) (phase_le g)
  change |(∫ v, g v ∂W.grid ((r:ℝ)/m) (move c y) m) -
    ∫ v, (translate c g) v ∂W.grid ((r:ℝ)/m) y m| ≤ _ at h₅
  have ht : ‖translate c g‖ ≤ ‖g‖ :=
    phase_size _ (norm_nonneg g) (fun z => phase_le g (move c z))
  have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6*(a:ℝ)*r)
  rw [abs_le] at h₃ h₄ h₅ ⊢
  constructor <;> linarith only [h₃,h₄,h₅,hh]

theorem SpatialData.clock_additive (hd : SpatialData F ν π σ q J a C)
    (hl : Continuous (timeMoment ν q)) (hc : ∀ y, Governs A y (L y)) (hs : PointTests A F)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, Nonempty (IntegralSolution μ U ν π (adjusted F ν q J a) σ q a y (L y)))
    (hi : mixedFinite F) : Additive A := by
  obtain ⟨D⟩ := hS (0,0)
  obtain ⟨W,hw⟩ := (D.continuousEquation hd.raw (hd.drift_continuous hl) hπ).frozen
  have h := (hd.split hw).joint hi
  apply hs.additive hc (C:=16*a) (by positivity)
  intro c t ht g
  exact hd.bound_of_clock hl hw e h hc hπ hS ⟨t,ht.le⟩ c g

-- claim: H5-t4-1@1
/-- Conditional version of Theorem 4.1. The representation provides
regularity of the spatial drift after matching the cutoffs, and the
localized integral identities.
The clock correction needs only continuity, even at infinite intensity. -/
theorem predictions_of_continuous_clock [SFinite du]
    (hr : SpatialData F ν π σ q J a C) (hu : Continuous (timeMoment ν q))
    (hc : Canonical A L)
    (hl : Measurable L) (hs : PointTests A F)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, Nonempty (IntegralSolution μ U ν π (adjusted F ν q J a) σ q a y (L y)))
    (hm : ∀ s, MeasurableSet s → Measurable fun y => F.K y s)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y))
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK F.K) Z) : Predictions L F.K :=
  predictions_of_additive hc (hr.clock_additive hu hc.laws hs hπ e hS hi)
    (clock_jumps hc hl hm hi hj)

#print axioms SpatialData.bound_of_clock
#print axioms SpatialData.clock_additive
#print axioms predictions_of_continuous_clock

end NonLocalLib.Application.H5Path
