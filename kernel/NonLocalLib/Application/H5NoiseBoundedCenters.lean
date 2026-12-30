module

public import NonLocalLib.Application.H5NoiseTestTranslations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, approximation on a bounded state region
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

/-- The probability space and the space of increments are allowed to
depend on the initial point. -/
structure RealizationSpace where
  samples : Type*
  blocks : Type*
  [events : MeasurableSpace samples]
  [observations : MeasurableSpace blocks]
  law : Measure samples
  [probability : IsProbabilityMeasure law]

attribute [local instance] RealizationSpace.events RealizationSpace.observations
  RealizationSpace.probability

universe us ub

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

/-- The displayed generator is used on smooth compact tests at a
starting point. It is not taken to be a graph core. -/
def OnSmooth (A : Action (Phase X)) (F : Coefficients X d) : Prop :=
  ∀ f : Phase X, SmoothTest f → ∀ z,
    Tendsto (fun t : ℝ => t⁻¹*(A.T t f z-f z)) (𝓝[>] 0) (𝓝 (formula F f z))

omit [BorelSpace X] [ProperSpace X] in
theorem OnSmooth.first (hs : OnSmooth A F) : FirstOrder A := by
  intro g hg c z
  have h := (hs _ (hg.move c) z).sub (hs _ hg (move c z))
  rw [formula_shift,sub_self] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change t⁻¹ * (_ - _) - t⁻¹ * (_ - _) =
    t⁻¹ * (A.T t (translate c g) z - translate c (A.T t g) z)
  rw [translate_eval,translate_eval]
  ring

#print axioms OnSmooth.first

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

theorem partition_frozen
    (mesh : ∀ r m, 0 < m → ItoPartition μ U ν v σ q a P r m) :
    ∃ W : Frozen X, ∀ z ξ, W.symbol z ξ = frozenPart ν (v z) (σ z) (q z) ξ := by
  let p := fun t : ℝ => mesh t.toNNReal 1 (by decide)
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

variable {D : ItoPartition μ U ν v σ q a P r m}
theorem BoundedIntegrals.exit_grid (I : BoundedIntegrals D π Y z R)
    (h : LipschitzNoise ν π v σ q C) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (hY : Measurable Y) (hm : 0 < m) (hR : 0 < R) (hδ : 0 < δ)
    (hn : r*C*(∫ ω, averageGap R r m (Y ω) ∂μ) ≤ (δ/2)^2 * (δ/3))
    (hd : r*C*(∫ ω, averageGap R r m (Y ω) ∂μ) ≤ (δ/2) * (δ/3)) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ.real s ≤ μ.real (along Y r R)ᶜ + δ ∧
      ∀ᵐ ω ∂μ, ω ∉ s → ∀ i ≤ m, ‖residual D.u D.k D.w z i ω - D.big i ω‖ ≤ δ := by
  have he : 0 < δ/2 := by positivity
  obtain ⟨hdm,hd'⟩ := drift_risk (μ:=μ) h.positive hY hR r m (δ/2)
  have hd'' := le_of_mul_le_mul_left (hd'.trans hd) he
  have hn' := le_of_mul_le_mul_left ((I.cross h hY hR he).trans hn) (sq_pos_of_pos he)
  refine ⟨(along Y r R)ᶜ ∪ (driftRisk Y C R r m (δ/2) ∪ crossEvent I.gap m (δ/2)),
    (along_meas hY r R).compl.union (hdm.union (cross_meas I.mart m _)),?_,?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add le_rfl
      ((measureReal_union_le _ _).trans (add_le_add hd'' hn'))).trans (by linarith))
  filter_upwards [I.local_bound h hπ hm hR] with ω ha
  intro hω i hi
  have hw : ω ∈ along Y r R := not_not.mp fun hu => hω (Or.inl hu)
  have h1 : ‖I.gap i ω‖ < δ/2 :=
    lt_of_not_ge fun hu => hω (Or.inr (Or.inr ⟨i,hi,hu⟩))
  have h2 : (r:ℝ)*C*averageGap R r m (Y ω) < δ/2 :=
    lt_of_not_ge fun hu => hω (Or.inr (Or.inl hu))
  exact (ha hw i hi).trans ((add_le_add h1.le h2.le).trans (by linarith))

#print axioms partition_frozen
#print axioms BoundedIntegrals.exit_grid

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

omit [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] in
theorem ItoPartition.exit_control (T : ItoPartition μ U ν v σ q a P r m)
    {E : ℝ} {s : Set Ω} (hs : MeasurableSet s) (hq : μ.real s ≤ E+δ)
    (hu : ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m, ‖residual T.u T.k T.w z i p - T.big i p‖ ≤ δ) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ.real s ≤ E+δ + (a:ℝ)*r ∧
      ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m, ‖residual T.u T.k T.w z i p‖ ≤ δ := by
  let N := T.N
  have hN := T.measurable
  have hc := T.poisson
  have hb := T.none
  have hv := (measurableSet_singleton (0:ℕ)).compl
  have hm := some_mark (a*r)
  rw [← hc,measureReal_def,Measure.map_apply hN hv,NNReal.coe_mul] at hm
  refine ⟨s ∪ N ⁻¹' {0}ᶜ, hs.union (hN hv),
    (measureReal_union_le _ _).trans (add_le_add hq hm),?_⟩
  filter_upwards [hb,hu] with p h₁ h₂
  intro hp i hi
  have hn : N p = 0 := by
    by_contra hx
    exact hp (Or.inr hx)
  have hh := h₂ (fun h => hp (Or.inl h)) i hi
  rw [h₁ hn i hi,sub_zero] at hh
  exact hh

theorem exit_approximation
    (mesh : ∀ m, 0 < m → ItoPartition μ U ν v σ q a P r m)
    (h : LipschitzNoise ν π v σ q C) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (hY : Measurable Y) (hR : 0 < R) (hδ : 0 < δ)
    (grids : ∀ m hm, Nonempty (BoundedIntegrals (mesh m hm) π Y z R)) :
    ∀ᶠ m : ℕ in atTop, ∀ hm : 0 < m,
      let T := mesh m hm
      ∃ s : Set Ω, MeasurableSet s ∧ μ.real s ≤ μ.real (along Y r R)ᶜ+δ+(a:ℝ)*r ∧
        ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m, ‖residual T.u T.k T.w z i p‖ ≤ δ := by
  have ht : Tendsto (fun m => (r:ℝ)*C*(∫ ω, averageGap R r m (Y ω) ∂μ))
      atTop (𝓝 0) := by
    simpa using (mean_gap_limit (μ:=μ) hY hR r).const_mul ((r:ℝ)*C)
  have h1 := ht.eventually (ge_mem_nhds (show 0 < (δ/2)^2*(δ/3) by positivity))
  have h2 := ht.eventually (ge_mem_nhds (show 0 < (δ/2)*(δ/3) by positivity))
  filter_upwards [h1,h2] with m hm₁ hm₂
  intro hm
  obtain ⟨I⟩ := grids m hm
  obtain ⟨s,hs,hq,hu⟩ := I.exit_grid h hπ hY hm hR hδ hm₁ hm₂
  exact (mesh m hm).exit_control hs hq hu

#print axioms ItoPartition.exit_control
#print axioms exit_approximation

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

theorem Frozen.same_step (he : W.symbol x = W'.symbol x) (h : ℝ≥0) :
    W.step h x = W'.step h x := by
  have := W.prob h h.2 x
  have := W'.prob h h.2 x
  apply Measure.ext_of_charFunDual
  funext ξ
  rw [W.exponent h h.2,W'.exponent h h.2,he]

omit [BorelSpace X] [ProperSpace X] in
theorem chain_value_bound (W : Frozen X) (h : ℝ≥0) (m : ℕ) (g : Phase X) (x : X × ℝ) :
    |chainValue W h m g x| ≤ ‖g‖ := by
  have : IsProbabilityMeasure (W.grid h x m) := W.grid_prob (t:=(h:ℝ)) h.2 x m
  exact avg_bound (phase_le g)

#print axioms Frozen.same_step
#print axioms chain_value_bound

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

/-- A concrete extension for computing the stochastic integral up to
any fixed radius. No uniform control in the radius is required. -/
structure ExtensionOn (ν : Measure V) (π : (X × ℝ) →L[ℝ] H)
    (v : X × ℝ → X × ℝ) (σ : X × ℝ → Fin p → X × ℝ)
    (q : X × ℝ → V → X × ℝ) (R : ℝ) where
  drift : X × ℝ → X × ℝ
  matrix : X × ℝ → Fin p → X × ℝ
  small : X × ℝ → V → X × ℝ
  constant : ℝ
  regular : LipschitzNoise ν π drift matrix small constant
  same : ∀ x, ‖x‖ ≤ R → drift x = v x ∧ matrix x = σ x ∧ small x = q x

variable {N : IntervalNoise μ U ν p}

def ExtensionOn.driver (E : ExtensionOn ν π v σ q R)
    (hπ : ∀ y, ‖y‖ ≤ ‖π y‖) (e : Axes H n) (Z : AdaptedPath N a P) :
    CommonDriver μ U ν π E.drift E.matrix E.small a P :=
  Z.driver (N.integrals E.regular hπ e) (E.regular.velocity hπ).measurable
    (E.regular.continuous_sigma hπ) π

/-- The same Brownian and compensated point drivers and the same path
are used throughout the localization. -/
def BallEquation (Z : AdaptedPath N a P)
    (hπ : ∀ y, ‖y‖ ≤ ‖π y‖) (e : Axes H n)
    (v : X × ℝ → X × ℝ) (σ : X × ℝ → Fin p → X × ℝ)
    (q : X × ℝ → V → X × ℝ) (z : X × ℝ) : Prop :=
  ∀ R, ∀ hR : 0 < R, ∃ E : ExtensionOn ν π v σ q R,
    (E.driver hπ e Z).SolvedAt E.regular e
      (π.continuous.comp (E.regular.velocity hπ)) z R hR

variable {Z : AdaptedPath N a P}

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

variable {Y₀ : U → X × ℝ} {v₀ : X × ℝ} {s₀ : Fin p → X × ℝ} {q₀ : V → X × ℝ}

def OnBalls (ν : Measure V) (π : (X × ℝ) →L[ℝ] H)
    (v : X × ℝ → X × ℝ) (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ) : Prop :=
  ∀ R, 0 < R → Nonempty (ExtensionOn ν π v σ q R)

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

def pairEnergy (π : (X × ℝ) →L[ℝ] H) (ν : Measure V)
    (v : X × ℝ → X × ℝ) (σ : X × ℝ → Fin p → X × ℝ)
    (q : X × ℝ → V → X × ℝ) (x z : X × ℝ) :=
  ‖π (v x-v z)‖^2 + ((∑ j, ‖π (σ x j-σ z j)‖^2) + ∫ u, ‖π (q x u-q z u)‖^2 ∂ν)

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

omit [ProperSpace X] [BorelSpace X] [CompleteSpace H] [MeasurableSpace X] in
theorem anchor_velocity (hC : 1 ≤ C) (he : pairEnergy π ν v σ q x z ≤ C*‖x-z‖^2) :
    ‖π (v x-v z)‖ ≤ C*‖x-z‖ := by
  have h₁ : ‖π (v x-v z)‖^2 ≤ C*‖x-z‖^2 :=
    (le_add_of_nonneg_right (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))).trans he
  have hC' := zero_le_one.trans hC
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact h₁.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hC]) (sq_nonneg _))

#print axioms anchor_velocity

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
omit [CompleteSpace H] [ProperSpace X] [BorelSpace X] in
theorem OnBalls.continuous (h : OnBalls ν π v σ q) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) :
    Continuous v ∧ Continuous σ := by
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt,← forall_and]
  intro x
  obtain ⟨E⟩ := h (‖x‖+1) (by positivity)
  have he := (continuous_norm.tendsto x).eventually (gt_mem_nhds (show ‖x‖ < ‖x‖+1 by linarith))
  exact ⟨(E.regular.velocity hπ).continuousAt.congr (he.mono fun y hy => (E.same y hy.le).1),
    (E.regular.continuous_sigma hπ).continuousAt.congr
      (he.mono fun y hy => (E.same y hy.le).2.1)⟩

def OnBalls.field (hl : OnBalls ν π v σ q) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (e : Axes H n) (N : IntervalNoise μ U ν p) : PointField N q := by
  classical
  have he (x : X × ℝ) : ∃ j : ℕ, ‖x‖ < (j:ℝ) := exists_nat_gt _
  let idx := fun x => Nat.find (he x)
  have hi : Measurable idx := measurable_find he
    (fun _ => measurableSet_lt measurable_id.norm measurable_const)
  let E := fun j : ℕ => Classical.choice (hl ((j:ℝ)+1) (by positivity))
  let D := fun j => N.integrals (E j).regular hπ e
  refine ⟨fun s t x => (D (idx x)).value s t x,?_,?_⟩
  · intro s t hst
    let f : ((X × ℝ) × U) × ℕ → X × ℝ := fun y => (D y.2).value s t y.1.1 y.1.2
    have hf : Measurable f := measurable_from_prod_countable_left
      (fun j => (D j).measurable _ _ hst)
    exact hf.comp (measurable_id.prodMk (hi.comp measurable_fst))
  intro s t hst x
  have hx : ‖x‖ ≤ (idx x:ℝ)+1 :=
    (Nat.find_spec (he x)).le.trans (le_add_of_nonneg_right zero_le_one)
  have hq := ((E (idx x)).same x hx).2.2
  rw [← hq]
  exact (D (idx x)).integral _ _ hst x

theorem OnBalls.partitions (hl : OnBalls ν π v σ q) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (e : Axes H n) (Z : AdaptedPath N a P) :
    Nonempty (∀ r m, 0 < m → ItoPartition μ U ν v σ q a P r m) :=
  ⟨Z.partition (hl.field hπ e N) (hl.continuous hπ).1.measurable (hl.continuous hπ).2⟩

#print axioms OnBalls.continuous
#print axioms OnBalls.partitions

end NonLocalLib.Application.H5Path
