module

public import NonLocalLib.Application.H5NoiseBoundedCenters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, localization and consistency of stochastic integrals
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

/-- An intrinsic local Lipschitz condition for the compensated equation.
Both estimates are required only on the specified closed ball. -/
structure LocalNoise (ν : Measure V) (π : X × ℝ →L[ℝ] H)
    (v : X × ℝ → X × ℝ) (σ : X × ℝ → Fin p → X × ℝ)
    (q : X × ℝ → V → X × ℝ) : Prop where
  measurable : ∀ x, Measurable (q x)
  square : ∀ x, Integrable (fun a => ‖q x a‖^2) ν
  local_bound : ∀ R > 0, ∃ C ≥ 0, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖π (v x-v y)‖ ≤ C*‖x-y‖ ∧
    (∑ j, ‖π (σ x j-σ y j)‖^2)+(∫ u, ‖π (q x u-q y u)‖^2 ∂ν) ≤ C*‖x-y‖^2

omit [BorelSpace X] [ProperSpace X] [CompleteSpace H] in
theorem LocalNoise.balls (hl : LocalNoise ν π v σ q) : OnBalls ν π v σ q := by
  intro R hR
  obtain ⟨C,hC,hb⟩ := hl.local_bound R hR
  have he (x y : X × ℝ) :=
    hb _ _ (radial_bound hR x) (radial_bound hR y)
  refine ⟨⟨v ∘ radial R,σ ∘ radial R,q ∘ radial R,4*C,?_,?_⟩⟩
  · refine ⟨by positivity,?_,fun x => hl.measurable _,fun x => hl.square _,?_⟩
    · intro x y
      refine (he x y).1.trans ((mul_le_mul_of_nonneg_left
        (radial_lipschitz hR x y) hC).trans ?_)
      linarith only [mul_nonneg hC (norm_nonneg (x-y))]
    intro x y
    refine (he x y).2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (radial_lipschitz hR x y) 2) hC).trans_eq ?_)
    ring
  intro x hx
  simp [radial_inside hR hx]

#print axioms LocalNoise.balls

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

omit [CompleteSpace H] [BorelSpace X] [ProperSpace X] in
/-- A single quadratic local Lipschitz condition on the SDE coefficients
is enough, and is equivalent to the split estimates. The large-jump
term is absent from both sides. -/
theorem local_noise_iff_quadratic :
    LocalNoise ν π v σ q ↔
      (∀ x, Measurable (q x)) ∧ (∀ x, Integrable (fun a => ‖q x a‖^2) ν) ∧
      ∀ R > 0, ∃ C ≥ 0, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
        pairEnergy π ν v σ q x y ≤ C * ‖x-y‖^2 := by
  constructor
  · intro hl
    refine ⟨hl.measurable,hl.square,fun R hR => ?_⟩
    obtain ⟨C,hC,h⟩ := hl.local_bound R hR
    refine ⟨C^2+C,by positivity,fun x y hx hy => ?_⟩
    obtain ⟨hv,he⟩ := h x y hx hy
    rw [add_mul]
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [mul_pow] at h₂
    exact add_le_add h₂ he
  rintro ⟨hm,hi,h⟩
  refine ⟨hm,hi,fun R hR => ?_⟩
  obtain ⟨C,hC,hb⟩ := h R hR
  refine ⟨max 1 C,by positivity,fun x y hx hy => ?_⟩
  have he := (hb x y hx hy).trans (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) C)
    (sq_nonneg _))
  exact ⟨anchor_velocity (le_max_left _ _) he,
    (le_add_of_nonneg_left (sq_nonneg _)).trans he⟩

#print axioms local_noise_iff_quadratic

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
    (hl : LocalNoise ν π v σ q) (hπ : ∀ y, ‖y‖ ≤ ‖π y‖) (e : Axes H n)
    (Z : AdaptedPath N a P)

def LocalNoise.fullDriver : CommonDriver μ U ν π v σ q a P :=
  Z.driver (hl.balls.field hπ e N) (hl.balls.continuous hπ).1.measurable
    (hl.balls.continuous hπ).2 π

variable (E : ExtensionOn ν π v σ q R)

omit [CompleteSpace H] in
theorem PointField.equal_in_ball (hR : 0 < R)
    (D : PointField N q) (D' : PointField N E.small)
    {l u : ℝ≥0} (h : l ≤ u) {x : Ω → X × ℝ}
    (hx : Measurable[N.history l] x) :
    ∀ᵐ ω ∂μ, ‖x ω‖ ≤ R → D.center π σ l u (x ω) ω =
      D'.center π E.matrix l u (x ω) ω := by
  have hval : ∀ᵐ ω ∂μ,
      D.value l u (radial R (x ω)) (N.w l u ω) =
      D'.value l u (radial R (x ω)) (N.w l u ω) := by
    have hm : Measurable (fun y : (X × ℝ) × U => (radial R y.1,y.2)) :=
      ((radial_continuous hR).measurable.comp measurable_fst).prodMk measurable_snd
    refine (N.fresh h).substitute (N.history.le _) hx (N.measurable h)
      ((D.measurable _ _ h).comp hm) ((D'.measurable _ _ h).comp hm) ?_
    intro y
    have hi := D'.integral l u h (radial R y)
    rw [(E.same _ (radial_bound hR _)).2.2] at hi
    exact ae_of_ae_map (N.measurable h).aemeasurable ((D.integral _ _ h _).unique hi)
  filter_upwards [hval] with ω hv hx'
  rw [radial_inside hR hx'] at hv
  simp only [center,randomPart,hv,(E.same _ hx').2.1]

theorem LocalNoise.agree_grid (hR : 0 < R) (r : ℝ≥0) (j : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ along Z.path r R →
      (hl.fullDriver hπ e Z).free r j ω = (E.driver hπ e Z).free r j ω := by
  filter_upwards [ae_all_iff.mpr fun i => PointField.equal_in_ball E hR
    (hl.balls.field hπ e N) (N.integrals E.regular hπ e)
    (knot_mono r (j+1) (Nat.le_succ i)) (Z.adapted _)] with ω h
  intro hω
  exact Finset.sum_congr rfl fun i hi => h i (hω _ (knot_le (Finset.mem_range.mp hi).le))

#print axioms PointField.equal_in_ball
#print axioms LocalNoise.agree_grid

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
    (hl : LocalNoise ν π v σ q) (hπ : ∀ y, ‖y‖ ≤ ‖π y‖) (e : Axes H n)
    (Z : AdaptedPath N a P)

variable (E : ExtensionOn ν π v σ q R)

def ExtensionOn.boundedIntegral (hR : 0 < R) (r : ℝ≥0) : Lp H 2 μ :=
  (E.driver hπ e Z).integral E.regular e (π.continuous.comp (E.regular.velocity hπ)) R hR r

def ExtensionOn.boundedSeq (hR : 0 < R) (r : ℝ≥0) (j : ℕ) : Lp H 2 μ :=
  (E.driver hπ e Z).localSeq E.regular e (π.continuous.comp (E.regular.velocity hπ)) R hR r j

theorem LocalNoise.local_agreement (hR : 0 < R) (r : ℝ≥0) (j : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ along Z.path r R →
      E.boundedSeq hπ e Z hR r j ω = (hl.fullDriver hπ e Z).free r j ω := by
  have h := (E.driver hπ e Z).local_eq E.regular e
    (π.continuous.comp (E.regular.velocity hπ)) hR r j
  filter_upwards [h,hl.agree_grid hπ e Z E hR r j] with ω h₁ h₂
  exact fun ha => (h₁ ha).trans (h₂ ha).symm

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem ExtensionOn.limit (hR : 0 < R) (r : ℝ≥0) :
    TendstoInMeasure μ (fun j => ⇑(E.boundedSeq hπ e Z hR r j)) atTop
      ⇑(E.boundedIntegral hπ e Z hR r) :=
  (E.driver hπ e Z).probability_limit E.regular e
    (π.continuous.comp (E.regular.velocity hπ)) hR r

include hl in
theorem LocalNoise.consistency {T : ℝ} (E' : ExtensionOn ν π v σ q T)
    (hR : 0 < R) (hT : 0 < T) (r : ℝ≥0) :
    ∀ᵐ ω ∂μ, ω ∈ along Z.path r R → ω ∈ along Z.path r T →
      E.boundedIntegral hπ e Z hR r ω = E'.boundedIntegral hπ e Z hT r ω := by
  obtain ⟨a,ha,hu⟩ := (E.limit hπ e Z hR r).exists_seq_tendsto_ae
  obtain ⟨b,hb,hw⟩ := ((E'.limit hπ e Z hT r).comp ha.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hu,hw,ae_all_iff.mpr (hl.local_agreement hπ e Z E hR r),
    ae_all_iff.mpr (hl.local_agreement hπ e Z E' hT r)] with ω h₁ h₂ he hf
  intro hr ht
  exact tendsto_nhds_unique (h₁.comp hb.tendsto_atTop)
    (h₂.congr' (Eventually.of_forall fun j => (hf (a (b j)) ht).trans (he _ hr).symm))

#print axioms LocalNoise.local_agreement
#print axioms ExtensionOn.limit
#print axioms LocalNoise.consistency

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
    (hl : LocalNoise ν π v σ q) (hπ : ∀ y, ‖y‖ ≤ ‖π y‖) (e : Axes H n)
    (Z : AdaptedPath N a P)

def LocalNoise.extendBall (j : ℕ) : ExtensionOn ν π v σ q ((j:ℝ)+1) :=
  Classical.choice (hl.balls _ (by positivity))

/-- The stochastic integral for the original coefficients. The finite
radius in this construction is selected path by path. -/
def LocalNoise.globalIto (r : ℝ≥0) (ω : Ω) : H :=
  (hl.extendBall ((hl.fullDriver hπ e Z).radius r ω)).boundedIntegral
    hπ e Z (by positivity) r ω

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [SecondCountableTopology H] in
theorem LocalNoise.ito_measurable (r : ℝ≥0) :
    Measurable (hl.globalIto hπ e Z r) := by
  classical
  let S := hl.fullDriver hπ e Z
  have hm : Measurable (S.radius r) :=
    measurable_find (S.radius_exists r) fun _ => along_meas S.measurable _ _
  let F := fun j => ⇑((hl.extendBall j).boundedIntegral hπ e Z (by positivity) r)
  have hh (j) : Measurable (F j) := (Lp.stronglyMeasurable
    ((hl.extendBall j).boundedIntegral hπ e Z (by positivity) r)).measurable
  have h : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hh
  change Measurable (Function.uncurry F ∘ (fun ω => (S.radius r ω,ω)))
  exact h.comp (hm.prodMk measurable_id)

theorem LocalNoise.restrict_global (E : ExtensionOn ν π v σ q R)
    (hR : 0 < R) (r : ℝ≥0) : ∀ᵐ ω ∂μ,
    ω ∈ along Z.path r R → hl.globalIto hπ e Z r ω = E.boundedIntegral hπ e Z hR r ω := by
  classical
  filter_upwards [ae_all_iff.mpr (fun j => hl.consistency hπ e Z
    (hl.extendBall j) E (by positivity) hR r)] with ω h
  let S := hl.fullDriver hπ e Z
  exact h (S.radius r ω) (Nat.find_spec (S.radius_exists r ω))

theorem LocalNoise.converges (r : ℝ≥0) :
    TendstoInMeasure μ ((hl.fullDriver hπ e Z).free r) atTop (hl.globalIto hπ e Z r) := by
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε =>
    tendsto_order.mpr ⟨fun d hd => Eventually.of_forall fun _ =>
      hd.trans_le measureReal_nonneg,fun δ hδ => ?_⟩
  obtain ⟨R,hR,_,ht⟩ := localization (μ:=μ) Z.measured r (half_pos hδ)
  obtain ⟨F⟩ := hl.balls R hR
  have hL := tendstoInMeasure_iff_measureReal_dist.mp (F.limit hπ e Z hR r) ε hε
  filter_upwards [hL.eventually (gt_mem_nhds (half_pos hδ))] with j hj
  let A := {ω | ε ≤ dist ((hl.fullDriver hπ e Z).free r j ω) (hl.globalIto hπ e Z r ω)}
  let B := {ω | ε ≤ dist (F.boundedSeq hπ e Z hR r j ω) (F.boundedIntegral hπ e Z hR r ω)}
  let E := along Z.path r R
  have he : A ∩ E =ᵐ[μ] B ∩ E := by
    filter_upwards [hl.restrict_global hπ e Z F hR r,hl.local_agreement hπ e Z F hR r j] with ω hi hf
    by_cases hω : ω ∈ E
    · simp only [A,B,mem_inter_iff,mem_ofPred_eq,hω,hi hω,hf hω]
    · simp [hω]
  have h : A ⊆ (A ∩ E) ∪ Eᶜ := fun ω hω => by
    by_cases h : ω ∈ E
    · exact Or.inl ⟨hω,h⟩
    · exact Or.inr h
  refine (measureReal_mono h).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  rw [measureReal_congr he]
  exact (add_lt_add_of_lt_of_le ((measureReal_mono inter_subset_left).trans_lt hj) ht).trans_eq
    (add_halves δ)

#print axioms LocalNoise.ito_measurable
#print axioms LocalNoise.restrict_global
#print axioms LocalNoise.converges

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

attribute [local instance] RealizationSpace.events RealizationSpace.observations
  RealizationSpace.probability

universe us ub

def LocallyRepresented (P : Measure (Path X)) (z : X × ℝ) (a : ℝ≥0)
    (ν : Measure V) (v : X × ℝ → X × ℝ) (σ : X × ℝ → Fin p → X × ℝ)
    (q : X × ℝ → V → X × ℝ) (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n) : Prop :=
  ∃ S : RealizationSpace.{us,ub}, ∃ N : IntervalNoise S.law S.blocks ν p,
    ∃ Z : AdaptedPath N a P, BallEquation Z hπ e v σ q z

end NonLocalLib.Application.H5Path
