module

public import NonLocalLib.Application.H5ClockGenerator
public import NonLocalLib.Application.H5NoiseGridCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, adapted inputs and stochastic integration by left sums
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
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))

/-- A single path with its finite-rate jump sum and its driving increments.
No isometry, convergence of stochastic integrals, or martingale hypothesis
on the sampled sums appears here. -/
structure CommonDriver (μ : Measure Ω) (U : Type*) [MeasurableSpace U] (ν : Measure V)
    (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ)
    (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ) (a : ℝ≥0)
    (P : Measure (Path X)) where
  path : Ω → Path X
  measurable : Measurable path
  atTime : ∀ r, SharedGrids μ U ν π v σ q a P r path
  oneField : ∀ t r, (atTime t).driver = (atTime r).driver
  large : ℝ≥0 → Ω → X × ℝ
  jumps : ∀ r m hm, ∀ i ≤ m, ((atTime r).grid m hm).big i =ᵐ[μ] large (knot r m i)

variable (S : CommonDriver μ U ν π v σ q a P)
include S hl e

theorem CommonDriver.costs :
    Continuous (singleCost π ν σ q) ∧ Continuous (Function.uncurry (noiseCost π ν σ q)) := by
  let D := (S.atTime 1).grid 1 Nat.one_pos
  have : IsProbabilityMeasure (μ.map (D.w 0)) := D.law Nat.one_pos
  have h : CommonNoise (μ.map (D.w 0)) ν (D.k 0) v σ q 1 := by
    simpa using D.noise 0 Nat.one_pos
  exact h.continuous_costs hl e

def CommonDriver.integral (R : ℝ) (hR : 0 < R) (r : ℝ≥0) : Lp H 2 μ :=
  (S.atTime r).integralValue (hl:=hl) (e:=e) (hv:=hv) (h₁:=(S.costs hl e).1) hR

#print axioms CommonDriver.costs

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

variable (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))

variable (S : CommonDriver μ U ν π v σ q a P)
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hR : 0 < R) (hm : 0 < m)

def CommonDriver.process (r : ℝ≥0) (j : ℕ) : Ω → H :=
  μ[⇑(S.integral hl e hv R hR r) | ((S.atTime r).grid m hm).ℱ j]

include hl e hv hR hm
theorem CommonDriver.last (r : ℝ≥0) :
    S.process hl e hv hR hm r m =ᵐ[μ] ⇑(S.integral hl e hv R hR r) := by
  have he := (S.atTime r).integral_meas (hl:=hl) (e:=e) (hv:=hv) (h₁:=(S.costs hl e).1) (hc:=(S.costs hl e).2) hR S.measurable
  rw [process, (S.atTime r).times m hm m le_rfl,last_knot r hm]
  exact condExp_of_aestronglyMeasurable' ((S.atTime r).history.le r) he
    ((Lp.memLp _).integrable (by norm_num))

#print axioms CommonDriver.last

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
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {W : IntervalNoise μ U ν p}

/-- Input from a weak solution: its path law and filtration, with the
large-jump sum and its Poisson clock. We need only the event of no
large jumps, not a moment assumption on their sizes. -/
structure AdaptedPath (W : IntervalNoise μ U ν p) (a : ℝ≥0)
    (P : Measure (Path X)) where
  path : Ω → Path X
  measured : Measurable path
  law : μ.map path = P
  adapted : ∀ r, Measurable[W.history r] (fun ω => path ω r)
  count : ℝ≥0 → Ω → ℕ
  large : ℝ≥0 → Ω → X × ℝ
  count_meas : ∀ r, Measurable (count r)
  poisson : ∀ r, μ.map (count r) = poissonMeasure (a*r)
  quiet : ∀ t r, t ≤ r → ∀ᵐ ω ∂μ, count r ω = 0 → large t ω = 0

variable (D : PointField W q) (Z : AdaptedPath W a P) {hm : 0 < m}

theorem knot_edge (r : ℝ≥0) (m : ℕ) (i : ℕ) :
    ((knot r m (i+1) - knot r m i : ℝ≥0) : ℝ) = (r:ℝ)/m := by
  rw [NNReal.coe_sub (knot_mono r m (Nat.le_succ i))]
  simp only [knot,NNReal.coe_mul,Nat.cast_succ,
    Real.coe_toNNReal _ (by positivity : 0 ≤ ((i:ℝ)+1) / m),
    Real.coe_toNNReal _ (by positivity : 0 ≤ (i:ℝ) / m)]
  ring

theorem knot_end (r : ℝ≥0) (hm : 0 < m) : knot r m m = r := by
  simp [knot,div_self (show (m:ℝ) ≠ 0 by positivity)]

omit [NormedSpace ℝ X] [ProperSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem AdaptedPath.endpoint (hm : 0 < m) (r : ℝ≥0) :
    μ.map (fun ω => Z.path ω (knot r m m)) = P.map (obs r) := by
  rw [knot_end r hm]
  conv_rhs => rw [← Z.law,Measure.map_map (obs_meas _) Z.measured]
  rfl

omit [NormedSpace ℝ X] [ProperSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem AdaptedPath.none (r : ℝ≥0) (m : ℕ) : ∀ᵐ ω ∂μ, Z.count r ω = 0 →
    ∀ i ≤ m, Z.large (knot r m i) ω = 0 := by
  filter_upwards [ae_all_iff.mpr (fun j : Fin (m+1) =>
    Z.quiet _ _ (knot_le (r:=r) (m:=m) (Nat.lt_succ_iff.mp j.isLt)))] with ω h
  exact fun he i hi => h ⟨i,Nat.lt_succ_iff.mpr hi⟩ he

#print axioms knot_edge
#print axioms knot_end
#print axioms AdaptedPath.endpoint
#print axioms AdaptedPath.none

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

variable (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))

variable (S : CommonDriver μ U ν π v σ q a P)
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hR : 0 < R) (hm : 0 < m)

def CommonDriver.SolvedAt (z : X × ℝ) (R : ℝ) (hR : 0 < R) : Prop :=
  ∀ r, ∀ᵐ ω ∂μ, ω ∈ along S.path r R →
    π (S.path ω r - z - S.large r ω) =
      (S.integral hl e hv R hR r) ω +
      ∫ t in Ioc (0:ℝ) (r:ℝ), physicalDrift π v R (S.path ω) t

include hl e hv hR hm
theorem CommonDriver.ball_nodes (hs : S.SolvedAt hl e hv z R hR) (r : ℝ≥0) :
    ∀ᵐ ω ∂μ, ω ∈ along S.path r R → ∀ j ≤ m,
      π (((S.atTime r).grid m hm).u j ω - z - ((S.atTime r).grid m hm).big j ω) =
        S.process hl e hv hR hm r j ω +
          prefixMean π v R r m j (preJump r (S.path ω)) := by
  have hA (j : ℕ) (hj : j ≤ m) :
      ∀ᵐ ω ∂μ, ω ∈ along S.path r R →
        π (((S.atTime r).grid m hm).u j ω - z - ((S.atTime r).grid m hm).big j ω) =
          S.process hl e hv hR hm r j ω +
            prefixMean π v R r m j (preJump r (S.path ω)) := by
    have hw : S.process hl e hv hR hm r j =ᵐ[μ]
        ⇑(S.integral hl e hv R hR (knot r m j)) :=
      (S.atTime r).project_value (hl:=hl) (e:=e) (hv:=hv) (h₁:=(S.costs hl e).1) (hc:=(S.costs hl e).2) hR S.measurable hm hj
        (S.atTime _) (S.oneField _ _)
    filter_upwards [hw,(S.atTime r).nodes m hm,S.jumps r m hm j hj,hs (knot r m j)]
      with ω hw' hx hj' he
    intro hω
    rw [hx j hj,hj',hw',drift_rescale]
    exact he (fun s hu => hω s (hu.trans (knot_le hj)))
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hA j)] with ω hw
  exact fun hω j hj => hw j hj hω

def CommonDriver.ball_grid (hs : S.SolvedAt hl e hv z R hR) (r : ℝ≥0) :
    BoundedIntegrals ((S.atTime r).grid m hm) π S.path z R where
  exactPart := S.process hl e hv hR hm r
  exactMart := martingale_condExp _ _ μ
  simpleMart := (simple_cells _ (((S.atTime r).grid m hm).frozenSteps hR)
    hl e hv (S.costs hl e).1).martingale
  nodes := (S.atTime r).nodes m hm
  solution := S.ball_nodes hl e hv hR hm hs r
  terminal := by
    have hY : MemLp (S.process hl e hv hR hm r m) 2 μ :=
      (Lp.memLp _).ae_eq (S.last hl e hv hR hm r).symm
    have hZ := hY.sub ((S.atTime r).sample_sq
      (hl:=hl) (e:=e) (hv:=hv) (h₁:=(S.costs hl e).1) hR hm)
    exact (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ
  costs := Eventually.of_forall fun _ => v_integrable hl (S.costs hl e).2 hR r m _
  integrable := expected_v_integrable hl (S.costs hl e).2 hR S.measurable r m
  isometry := by
    refine Eq.trans (integral_congr_ae ?_)
      ((S.atTime r).integral_dist (hl:=hl) (e:=e) (hv:=hv) (h₁:=(S.costs hl e).1) (hc:=(S.costs hl e).2) hR S.measurable hm)
    filter_upwards [S.last hl e hv hR hm r] with ω he
    rw [he]
    rfl

#print axioms CommonDriver.ball_nodes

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
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {W : IntervalNoise μ U ν p}

variable (Z : AdaptedPath W a P) (D : PointField W q)
    (hv : Measurable v) (hs : Continuous σ)

def AdaptedPath.partition (r : ℝ≥0) (m : ℕ) (hm : 0 < m) :
    ItoPartition μ U ν v σ q a P r m where
  u i ω := Z.path ω (knot r m i)
  w i := W.w (knot r m i) (knot r m (i+1))
  k i := stateStep (knot r m (i+1)-knot r m i) v σ W.G
    (D.value (knot r m i) (knot r m (i+1)))
  ℱ := ⟨fun i => W.history (knot r m i), fun _ _ h => W.history.mono (knot_mono r m h),
    fun _ => W.history.le _⟩
  states i _ := Z.adapted _
  blocks i _ := W.adapted _ _ (knot_mono r m (Nat.le_succ i))
  fresh i _ := W.fresh (knot_mono r m (Nat.le_succ i))
  endpoint := Z.endpoint hm r
  noise i _ := by
    have hi := knot_mono r m (Nat.le_succ i)
    have := W.probability hi
    rw [← knot_edge r m i]
    exact (W.block _ _ hi).common hv hs (D.measurable _ _ hi) (D.integral _ _ hi)
  N := Z.count r
  big i := Z.large (knot r m i)
  measurable := Z.count_meas r
  poisson := Z.poisson r
  none := Z.none r m

omit [CompleteSpace H] in
theorem PointField.centered (D : PointField W q) (hs : Continuous σ)
    (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ) {l u : ℝ≥0} (h : l ≤ u)
    {x : Ω → X × ℝ} (hx : Measurable[W.history l] x) :
    ∀ᵐ ω ∂μ, centeredBlock π v (stateStep (u-l) v σ W.G (D.value l u))
      ((u-l:ℝ≥0):ℝ) (x ω,W.w l u ω) = D.center π σ l u (x ω) ω := by
  filter_upwards [D.eval π hs h hx] with ω he
  rw [he]
  simp only [centeredBlock, stateStep, levyStep, randomPart, map_add, map_smul]
  abel

def AdaptedPath.shared (π : X × ℝ →L[ℝ] H) (r : ℝ≥0) :
    SharedGrids μ U ν π v σ q a P r Z.path where
  grid := Z.partition D hv hs r
  history := W.history
  driver := D.center π σ
  diagonal := D.refl π σ
  add _ _ _ h₁ h₂ _ hx := D.add π hs h₁ h₂ hx
  times _ _ _ _ := rfl
  nodes _ _ := Eventually.of_forall (fun _ _ _ => rfl)
  same m hm i _ x hx := by
    have h := D.centered hs π v (knot_mono r m (Nat.le_succ i)) (x:=x) hx
    rw [knot_edge] at h
    exact h

def AdaptedPath.driver (π : X × ℝ →L[ℝ] H) :
    CommonDriver μ U ν π v σ q a P where
  path := Z.path
  measurable := Z.measured
  atTime := Z.shared D hv hs π
  oneField _ _ := rfl
  large := Z.large
  jumps _ _ _ _ _ := Eventually.of_forall fun _ => rfl

#print axioms PointField.centered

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

variable (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))

variable (S : CommonDriver μ U ν π v σ q a P)

/-- Integrate the unmodified left-endpoint coefficients on each interval. -/
def CommonDriver.free (r : ℝ≥0) (j : ℕ) (ω : Ω) : H :=
  ∑ i ∈ Finset.range (j+1), (S.atTime r).driver (knot r (j+1) i)
    (knot r (j+1) (i+1)) (S.path ω (knot r (j+1) i)) ω

def CommonDriver.localSeq (R : ℝ) (hR : 0 < R) (r : ℝ≥0) (j : ℕ) : Lp H 2 μ :=
  (S.atTime r).vector hl e hv (S.costs hl e).1 hR j

include hl e hv

theorem CommonDriver.local_eq (hR : 0 < R) (r : ℝ≥0) (j : ℕ) : ∀ᵐ ω ∂μ,
    ω ∈ along S.path r R → S.localSeq hl e hv R hR r j ω = S.free r j ω := by
  have h := (S.atTime r).sample_sq (hl:=hl) (e:=e) (hv:=hv) (h₁:=(S.costs hl e).1)
    hR (Nat.succ_pos j)
  filter_upwards [h.coeFn_toLp,(S.atTime r).field_formula hR (Nat.succ_pos j) le_rfl]
    with ω he hf
  intro hω
  refine he.trans (hf.trans ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [radial_inside hR (hω _ (knot_le (Finset.mem_range.mp hi).le))]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem CommonDriver.probability_limit (hR : 0 < R) (r : ℝ≥0) :
    TendstoInMeasure μ (fun j => ⇑(S.localSeq hl e hv R hR r j)) atTop
      ⇑(S.integral hl e hv R hR r) :=
  tendstoInMeasure_of_tendsto_Lp
    ((S.atTime r).converges hl e hv (S.costs hl e).2 (S.costs hl e).1 hR S.measurable)

#print axioms CommonDriver.local_eq
#print axioms CommonDriver.probability_limit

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

variable (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))

variable (S : CommonDriver μ U ν π v σ q a P)

omit [BorelSpace X] [ProperSpace X] [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem CommonDriver.radius_exists (r : ℝ≥0) (ω : Ω) :
    ∃ j : ℕ, ω ∈ along S.path r ((j:ℝ)+1) := by
  obtain ⟨j,hj⟩ := path_compact_bound (S.path ω) r
  exact ⟨j,fun t ht => (hj t ht).trans (le_add_of_nonneg_right zero_le_one)⟩

open scoped Classical in
def CommonDriver.radius (r : ℝ≥0) (ω : Ω) := Nat.find (S.radius_exists r ω)

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

include hl e hv

#print axioms CommonDriver.radius_exists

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

variable (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))

variable (S : CommonDriver μ U ν π v σ q a P)

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [NormedSpace ℝ X] in
theorem sample_closed {u : ℝ≥0} {Z : Path X} (hz : ∀ t ≤ r, ‖Z t‖ ≤ R)
    (hu : u ≤ r) : ‖sample true u Z‖ ≤ R := by
  rcases eq_zero_or_pos u with h|h
  · subst u
    rw [sample_zero]
    exact hz _ hu
  obtain ⟨w,hw⟩ := Z.property.left u h
  have he : sample true u Z = w := (hw.comp (from_left h)).limUnder_eq
  rw [he]
  apply le_of_tendsto (hw.comp (from_left h)).norm
  filter_upwards [(from_left h).eventually self_mem_nhdsWithin] with j hj
  exact hz _ ((show timeAt true j u < u from hj).le.trans hu)

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [CompleteSpace H] in
theorem drift_free (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ)
    {Z : Path X} (hz : ∀ t ≤ r, ‖Z t‖ ≤ R) (hR : 0 < R) :
    (∫ t in Ioc (0:ℝ) (r:ℝ), π (v (sample true t.toNNReal Z))) =
      ∫ t in Ioc (0:ℝ) (r:ℝ), physicalDrift π v R Z t := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hu : t.toNNReal ≤ r := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1.le]
    exact ht.2
  rw [physicalDrift,radial_inside hR (sample_closed hz hu)]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

include hl e hv

#print axioms sample_closed
#print axioms drift_free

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

omit [CompleteSpace H] in
theorem Axes.finite (e : Axes H n) : FiniteDimensional ℝ H := by
  let T : H →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun i => (e.atIndex i).toLinearMap)
  refine FiniteDimensional.of_injective T ?_
  intro x y h
  have h0 (i) : e.atIndex i (x-y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrFun h i
  have hh := e.parseval (x-y)
  simpa [h0, sub_eq_zero] using hh

#print axioms Axes.finite

end NonLocalLib.Application.H5Path
