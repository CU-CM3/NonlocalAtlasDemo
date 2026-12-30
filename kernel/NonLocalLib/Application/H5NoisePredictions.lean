module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import NonLocalLib.Application.H5NoiseKernelLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, time-homogeneous predictions under a regular SDE representation

Meerschaert and Straka (2014), pp. 1702–1703 and 1710–1711, Theorem
4.1. This implication uses the explicit locally regular driving
representation of the given law and the generator on smooth compact
tests. The drift in the equation is allowed to differ from the drift
in (2.5).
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

variable {N : IntervalNoise μ U ν p} {Z : AdaptedPath N a P}

theorem BallEquation.near (hπ : ∀ y, ‖y‖ ≤ ‖π y‖)
    (e : Axes H n) (hs : BallEquation Z hπ e v σ q z) :
    ∃ W : Frozen X, (∀ x ξ, W.symbol x ξ = frozenPart ν (v x) (σ x) (q x) ξ) ∧
      RegularNear U W π := by
  have hl : OnBalls ν π v σ q := fun R hR => ⟨(hs R hR).choose⟩
  obtain ⟨mesh⟩ := hl.partitions hπ e Z
  obtain ⟨W,hw⟩ := partition_frozen mesh
  refine ⟨W,hw,fun x => ⟨budgetAt ν π v σ q x,le_max_left _ _,fun R hR => ?_⟩⟩
  obtain ⟨E⟩ := hl (R+‖x‖) (by positivity)
  let mesh' := fun r => ((E.driver hπ e Z).atTime r).grid
  obtain ⟨W',hw'⟩ := partition_frozen mesh'
  have hr := refined_steps mesh' E.regular hπ e hw'
  refine ⟨W',?_,⟨hπ,fun y => ?_⟩,?_⟩
  · intro y hy
    have h := (norm_le_norm_sub_add y x).trans (add_le_add hy le_rfl)
    obtain ⟨h₁,h₂,h₃⟩ := E.same y h
    funext ξ
    rw [hw',hw,h₁,h₂,h₃]
  · obtain ⟨D,hD,hd⟩ := hr y
    refine ⟨D,hD,fun h hh => ?_⟩
    obtain ⟨ρ,hρ,k,hk,_⟩ := hd h hh
    exact ⟨ρ,hρ,k,hk⟩
  obtain ⟨h₁,h₂,h₃⟩ := E.same x (le_add_of_nonneg_left hR.le)
  have h := hr x
  unfold budgetAt singleCost at h ⊢
  rw [h₁,h₂,h₃] at h
  exact h

variable {W' : Frozen X}
omit [ProperSpace X] [BorelSpace X] in
theorem Frozen.same_increment (h : ℝ≥0) (hs : W.step h x = W'.step h x) :
    W.increment h x = W'.increment h x := by
  rw [increment,increment,hs]

omit [CompleteSpace H] in
theorem RegularNear.pair (hl : RegularNear U W π) (x y : X × ℝ) :
    ∃ W' : Frozen X, RegularIncrements U W' π ∧
      (∀ r, W'.increment r x = W.increment r x) ∧
      (∀ r, W'.increment r y = W.increment r y) := by
  obtain ⟨B,_,h⟩ := hl x
  obtain ⟨W',hw,hr,_⟩ := h (‖y-x‖+1) (by positivity)
  have hx : ‖x-x‖ ≤ ‖y-x‖+1 := by simp; positivity
  exact ⟨W',hr,fun r => Frozen.same_increment r (Frozen.same_step (hw _ hx) r),
    fun r => Frozen.same_increment r (Frozen.same_step
      (hw _ (le_add_of_nonneg_right zero_le_one)) r)⟩

#print axioms BallEquation.near
#print axioms Frozen.same_increment
#print axioms RegularNear.pair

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

theorem RegularNear.short_freeze (hl : RegularNear U W π) (z : X × ℝ)
    (hg : Test2 g) (he : 0 < ε) :
    ∀ᶠ (r : ℝ≥0) in 𝓝 0, ∀ m : ℕ, 0 < m →
      |chainValue W (r/m) m g z - slideAvg (W.increment r z) g z| ≤
        (r:ℝ)*ε := by
  obtain ⟨B,hB,hext⟩ := hl z
  have hb : 0 < B := zero_lt_one.trans_le hB
  let G := ε/(12*B)
  have hG : 0 < G := by unfold G; positivity
  let R := 1+2*‖g‖/G
  have hR : 0 < R := by unfold R; positivity
  have hcap : 2*‖g‖ ≤ G*R^2 := by
    rw [mul_comm G,← div_le_iff₀ hG]
    unfold R
    nlinarith [sq_nonneg (2*‖g‖/G),show 0 ≤ 2*‖g‖/G by positivity]
  obtain ⟨W',hw,hr,D,hD,hk⟩ := hext R hR
  have heq : G*2*(3*B) = ε/2 := by unfold G; field_simp; ring
  have ht : Tendsto (fun r : ℝ≥0 => Real.exp ((r:ℝ)*(5*D+B))) (𝓝 0) (𝓝 1) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mul_const (5*D+B)).rexp
  filter_upwards [ht.eventually_le_const (by norm_num : (1:ℝ) < 2),
    ge_mem_nhds (show (0:ℝ≥0) < 1 by positivity),
    hr.freeze z hg (half_pos he)] with r ht' h1 hf m hm
  have hh : (r/m:ℝ≥0) ≤ 1 :=
    (div_le_self (by positivity) (by exact_mod_cast hm)).trans h1
  obtain ⟨ρ,hρ,k,bk,hp⟩ := hk (r/m) (by exact_mod_cast hh)
  have hc := bk.short_transfer (zero_le_one.trans hD) hb.le hG.le hp
    hr.dominates hcap hR hw m z
  rw [split_mesh r hm,sub_self,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
    abs_sub_comm] at hc
  have hx : ‖z-z‖ ≤ R := by simpa using hR.le
  have hi : W'.increment r z = W.increment r z := by
    rw [Frozen.increment,Frozen.increment,Frozen.same_step (hw z hx)]
  rw [← hi]
  refine (abs_sub_le _ _ _).trans ((add_le_add hc (hf m hm)).trans ?_)
  have hv := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ G*((r:ℝ)*(3*B)))
  linarith only [hv,congrArg (fun a : ℝ => (r:ℝ)*a) heq]

#print axioms RegularNear.short_freeze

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

theorem RegularNear.freezing (hl : RegularNear U W π) : Freezing W := by
  refine ⟨fun _ => hl.short_freeze _,?_,?_⟩
  · intro g ε z hg he
    obtain ⟨W',hr,hw,_⟩ := hl.pair z z
    have ho := hr.local_osc z hg he
    simp_rw [hw] at ho
    exact ho
  intro g ε z hg he
  obtain ⟨W',hr,hw,_⟩ := hl.pair z z
  have ho := hr.far z hg he
  simp_rw [hw] at ho
  exact ho

attribute [local instance] RealizationSpace.events RealizationSpace.observations
  RealizationSpace.probability

universe us ub

theorem open_ball_cost (hs : FirstOrder A)
    (hc : ∀ y, Governs A y (L y))
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, LocallyRepresented.{us,ub} (L y) y a ν v σ q hπ e) (c : ℝ) :
    LinearCost A c (8*(a:ℝ)) := by
  obtain ⟨S,N,Z,hZ⟩ := hS (0,0)
  obtain ⟨W,hw,hr⟩ := hZ.near hπ e
  refine freezing_cost (a:=a) hr.freezing hs ?_ c
  intro y
  obtain ⟨S',N',Z',hE⟩ := hS y
  exact hE.full_control hc hπ e hw

/-- A global path, local estimates and a compact smooth generator formula
suffice. The driving equation need not have any prescribed growth rate
at infinity. No relation between truncations is required. -/
theorem predictions_of_open_balls [SFinite du]
    (hc : Canonical A L) (hl : Measurable L) (hs : OnSmooth A F)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, LocallyRepresented.{us,ub} (L y) y a ν v σ q hπ e)
    (hm : ∀ s, MeasurableSet s → Measurable fun y => F.K y s)
    (hi : mixedFinite F) (ht : Elapsed du)
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK F.K) Z) : Predictions L F.K :=
  predictions_of_law hc hl (fun c =>
    ⟨8*(a:ℝ),by positivity,open_ball_cost hs.first hc.laws hπ e hS c⟩) hm hi ht hj

#print axioms RegularNear.freezing
#print axioms open_ball_cost
#print axioms predictions_of_open_balls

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

/-- Operational time in the compensator of (2.11). -/
def positiveTime : Measure ℝ≥0 :=
  (volume.restrict (Ioi (0:ℝ))).map Real.toNNReal

theorem positive_time_sfinite : SFinite positiveTime := by
  unfold positiveTime
  infer_instance

theorem positive_time_elapsed : Elapsed positiveTime := by
  intro u
  have hm : Measurable Real.toNNReal := by fun_prop
  have hs : Real.toNNReal ⁻¹' Ioc 0 u ∩ Ioi 0 = Ioc (0:ℝ) (u:ℝ) := by
    ext x
    simp [Real.toNNReal_pos,Real.toNNReal_le_iff_le_coe,and_left_comm,and_comm]
  rw [positiveTime,Measure.map_apply hm measurableSet_Ioc,
    Measure.restrict_apply (hm measurableSet_Ioc),hs,Real.volume_Ioc,sub_zero,
    ENNReal.ofReal_coe_nnreal]

#print axioms positive_time_sfinite
#print axioms positive_time_elapsed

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

universe us ub

/-- A sufficient precise interpretation of the regular SDE in section 2.
The generator identity is pointwise on compact smooth tests. The only
regularity here is on the actual driving terms. The path laws, rather
than any chosen coefficients, are common to the SDE and (2.5). -/
theorem predictions_of_physical_law
    (hc : Canonical A L) (hs : OnSmooth A F)
    (hr : LocalNoise ν π v σ q) (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, hr.represents.{us,ub} hπ e (L y) y a)
    (hm : ∀ s, MeasurableSet s → Measurable fun y => F.K y s) (hi : mixedFinite F)
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) positiveTime (clockK F.K) Z) : Predictions L F.K := by
  have := positive_time_sfinite
  exact predictions_of_open_balls hc hc.measured_laws hs hπ e
    (fun y => hr.to_balls hπ e (hS y)) hm hi positive_time_elapsed hj

#print axioms predictions_of_physical_law

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path.Physical
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Coordinates (d : ℕ) := WithLp 2 (Space d × ℝ)
variable {d : ℕ}

def embed (d : ℕ) : Space d × ℝ →L[ℝ] Coordinates d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) ℝ).symm.toContinuousLinearMap

theorem dominates (z : Space d × ℝ) : ‖z‖ ≤ ‖embed d z‖ := by
  rw [Prod.norm_def,WithLp.prod_norm_eq_of_L2]
  change max ‖z.1‖ ‖z.2‖ ≤ Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  apply max_le
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

def axes (d : ℕ) : Axes (Coordinates d) (Module.finrank ℝ (Coordinates d)) where
  atIndex i := innerSL ℝ ((stdOrthonormalBasis ℝ (Coordinates d)) i)
  parseval x := ((stdOrthonormalBasis ℝ (Coordinates d)).sum_sq_inner_right x).symm

open scoped Classical in
def truncation (y : Space d × ℝ) (i : Fin d) : ℝ :=
  if (∀ j, |y.1 j| ≤ 1) ∧ |y.2| ≤ 1 then y.1 i else 0

/-- The spatial coordinates and the full rectangular truncation of (2.5).
The physical time direction is uncompensated in the displayed generator. -/
def coefficients (b : Space d → Fin d → ℝ) (γ : Space d → ℝ)
    (a : Space d → Fin d → Fin d → ℝ) (K : Space d → Measure (Space d × ℝ)) :
    Coefficients (Space d) d where
  e i := EuclideanSpace.single i (1:ℝ)
  b := b
  γ := γ
  a := a
  trunc := truncation
  K := K

#print axioms dominates

end NonLocalLib.Application.H5Path.Physical

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo Physical

universe us ub
variable {d p : ℕ} {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {A : Action (Phase (Space d))} {L : Family (Space d)}
    {b : Space d → Fin d → ℝ} {γ : Space d → ℝ} {M : Space d → Fin d → Fin d → ℝ}
    {K : Space d → Measure (Space d × ℝ)}
    {v : Space d × ℝ → Space d × ℝ}
    {σ : Space d × ℝ → Fin p → Space d × ℝ}
    {q : Space d × ℝ → V → Space d × ℝ} {a : ℝ≥0}

-- claim: H5-t4-1@1
/-- Time-homogeneous predictions with the exact spatial box of (2.5).
Here the regular-equation reading of section 2 is explicit. The drift v
in the equation is deliberately left distinct from b in the formula.
The conclusion includes normalization at reachable ages. -/
theorem predictions_of_euclidean_sde
    (hc : Canonical A L)
    (hs : OnSmooth A (coefficients b γ M K))
    (hr : LocalNoise ν (embed d) v σ q)
    (hS : ∀ y, hr.represents.{us,ub} dominates (axes d) (L y) y a)
    (hm : ∀ s, MeasurableSet s → Measurable fun y => K y s)
    (hi : ∀ x, Integrable (fun u => min 1 (‖u.1‖^2 + |u.2|)) (K x))
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) positiveTime (clockK K) Z) : Predictions L K :=
  predictions_of_physical_law hc hs hr dominates (axes d) hS hm hi hj

#print axioms predictions_of_euclidean_sde

end NonLocalLib.Application.H5Path
