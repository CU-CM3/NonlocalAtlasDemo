module

public import NonLocalLib.Application.H5NoiseStoppedPaths
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, measurable families of frozen distributions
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

variable {Λ : (X × ℝ) → Measure (X × ℝ)} [∀ z, IsFiniteMeasure (Λ z)]

omit [NormedSpace ℝ X] in
theorem measurable_average
    (hl : ∀ f : Phase X, Measurable (fun z => ∫ y, f y ∂Λ z))
    {u : X × ℝ → ℝ} (hc : Continuous u) (hb : ∀ y, |u y| ≤ 1) :
    Measurable (fun z => ∫ y, u y ∂Λ z) := by
  let f := fun (n : ℕ) (x : X × ℝ) => min 1 (max 0 ((n:ℝ)+1-‖x‖)) * u x
  have hcont (n) : Continuous (f n) := by unfold f; fun_prop
  have hz (n : ℕ) : Tendsto (f n) (cocompact _) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isCompact_closedBall (0:X × ℝ) ((n:ℝ)+1)).compl_mem_cocompact] with x hx
    have h : (n:ℝ)+1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    simp [f,max_eq_left (sub_nonpos.mpr h.le)]
  let φ : ℕ → Phase X := fun n => ⟨⟨f n,hcont n⟩,hz n⟩
  refine measurable_of_tendsto_metrizable (fun n => hl (φ n)) (tendsto_pi_nhds.mpr fun z => ?_)
  change Tendsto (fun n => ∫ y, f n y ∂Λ z) atTop _
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (hcont n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with y
    simp only [Real.norm_eq_abs,f,abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ min 1 (max 0 ((n:ℝ)+1-‖y‖)))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)).trans (hb _)
  filter_upwards with y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖y‖)] with n hn
  have ht : 1 ≤ max 0 ((n:ℝ)+1-‖y‖) := le_max_of_le_right (by linarith)
  simp [f,min_eq_left ht]

omit [NormedSpace ℝ X] in
theorem closed_average
    (hl : ∀ f : Phase X, Measurable (fun z => ∫ y, f y ∂Λ z))
    {s : Set (X × ℝ)} (hs : IsClosed s) :
    Measurable (fun z => Λ z s) := by
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have hd (n) : 0 < δ n := by unfold δ; positivity
  let u := fun n y => (thickenedIndicator (hd n) s y:ℝ)
  have hm (n) : Measurable (fun z => ∫ y, u n y ∂Λ z) := by
    apply measurable_average hl (NNReal.continuous_coe.comp (thickenedIndicator (hd n) s).continuous)
    intro y
    change |(thickenedIndicator (hd n) s y:ℝ)| ≤ 1
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one (hd n) s y
  have h : Measurable (fun z => (Λ z).real s) :=
    measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr fun z =>
      tendsto_integral_thickenedIndicator_of_isClosed (Λ z) hs hd
        tendsto_one_div_add_atTop_nhds_zero_nat)
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h.ennreal_ofReal

#print axioms measurable_average
#print axioms closed_average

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

variable {Λ : (X × ℝ) → Measure (X × ℝ)} [∀ z, IsFiniteMeasure (Λ z)]

theorem measurable_on_system {α β : Type*} [m : MeasurableSpace α] [MeasurableSpace β]
    {M : β → Measure α} [∀ y, IsFiniteMeasure (M y)]
    {C : Set (Set α)} (hC : m = MeasurableSpace.generateFrom C)
    (hp : IsPiSystem C) (ht : Measurable (fun z => M z univ))
    (h : ∀ s ∈ C, Measurable (fun z => M z s)) : Measurable M := by
  refine Measure.measurable_of_measurable_coe M (fun s hs => ?_)
  refine MeasurableSpace.induction_on_inter
    (C:=fun s _ => Measurable (fun z => M z s)) hC hp (by simp) h ?_ ?_ s hs
  · intro u hu hm
    simp_rw [measure_compl hu (measure_ne_top _ _)]
    exact ht.sub hm
  intro u hd hu hm
  simp_rw [measure_iUnion hd hu]
  exact Measurable.tsum hm

omit [NormedSpace ℝ X] in
theorem measurable_by_phase
    (hl : ∀ f : Phase X, Measurable (fun z => ∫ y, f y ∂Λ z)) :
    Measurable Λ := by
  refine measurable_on_system (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed (closed_average hl isClosed_univ) ?_
  exact fun _ hs => closed_average hl hs

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] [NormedAddCommGroup X]
    [∀ z, IsFiniteMeasure (Λ z)] in
theorem measurable_restricted {s : Set (X × ℝ)} (h : Measurable Λ)
    (hs : MeasurableSet s) : Measurable (fun z => (Λ z).restrict s) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  simp only [Measure.restrict_apply ht]
  exact (Measure.measurable_coe (ht.inter hs)).comp h

omit [NormedSpace ℝ X] [ProperSpace X] [∀ z, IsFiniteMeasure (Λ z)] in
theorem measure_to_phase (h : Measurable Λ) (hb : ∀ z, Λ z univ ≤ 1) (f : Phase X) :
    Measurable (fun z => ∫ y, f y ∂Λ z) := by
  let d : Kernel (X × ℝ) (X × ℝ) := ⟨Λ,h⟩
  have hκ : IsFiniteKernel d := ⟨1,ENNReal.one_lt_top,hb⟩
  exact (((map_continuous f).measurable.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=d)).measurable

#print axioms measurable_on_system
#print axioms measurable_by_phase
#print axioms measurable_restricted
#print axioms measure_to_phase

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

variable (hc : Canonical A L)
    {I : Finset ℝ≥0} {J : ℝ≥0 → Set (X × ℝ)} {w : ℝ≥0}
include hc
omit [NormedSpace ℝ X] in
theorem Canonical.measured_advance (hu : u ≤ w) (hi : ∀ i ∈ I, i ≤ u)
    (hd : ∀ i, MeasurableSet (J i))
    (he : Measurable fun z => ((L z).restrict (strip I J)).map (obs u)) :
    Measurable fun z => ((L z).restrict (strip I J)).map (obs w) := by
  have hL (z) : IsProbabilityMeasure (L z) := (hc.laws z).prob
  have hb (z) : (((L z).restrict (strip I J)).map (obs u)) univ ≤ 1 := by
    rw [Measure.map_apply (obs_meas _) MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]
    exact prob_le_one
  apply measurable_by_phase
  intro g
  have hm (f : Phase X) (P : Measure (Path X)) (i : ℝ≥0) :
      (∫ y, f y ∂P.map (obs i)) = ∫ p, f (p i) ∂P :=
    integral_map (obs_meas i).aemeasurable (map_continuous f).measurable.aestronglyMeasurable
  have hv := measure_to_phase he hb (A.T (w-u) g)
  simp_rw [hm] at hv ⊢
  simp_rw [show ∀ z, (∫ p in strip I J, g (p w) ∂L z) =
    ∫ p in strip I J, A.T (w-u) g (p u) ∂L z from
    fun z => (hc.laws z).markov u w hu I hi J hd g]
  exact hv

omit [NormedSpace ℝ X] in
theorem Canonical.measured_marginals
    (hd : ∀ i, MeasurableSet (J i)) (I : Finset ℝ≥0) :
    ∀ w, (∀ i ∈ I, i ≤ w) →
      Measurable fun z => ((L z).restrict (strip I J)).map (obs w) := by
  induction I using Finset.induction_on_max with
  | empty =>
    intro w _
    apply hc.measured_advance zero_le (by simp) hd
    have ht (z) : (L z).map (obs 0) = Measure.dirac z := by
      have := (hc.laws z).prob
      rw [Measure.map_congr (show obs 0 =ᵐ[L z] (fun _ => z) from (hc.laws z).initial)]
      simp
    simpa [strip,ht] using (Measure.measurable_dirac (α:=X × ℝ))
  | insert a I ha ih =>
    intro w hw
    apply hc.measured_advance (hw a (Finset.mem_insert_self _ _)) ?_ hd
    · have he := measurable_restricted (ih a fun i hi => (ha i hi).le) (hd a)
      have eq : strip (insert a I) J = obs a ⁻¹' J a ∩ strip I J := by
        ext p
        simp [strip,obs,Set.mem_pi]
      simp only [eq]
      simpa only [Measure.restrict_map (obs_meas a) (hd a),
        Measure.restrict_restrict ((obs_meas a) (hd a))] using he
    intro i hi
    rcases Finset.mem_insert.mp hi with h|h
    · exact h.le
    exact (ha i h).le

#print axioms Canonical.measured_advance
#print axioms Canonical.measured_marginals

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

omit [NormedSpace ℝ X] in
theorem Canonical.measured_laws (hc : Canonical A L) : Measurable L := by
  have hL (z) : IsProbabilityMeasure (L z) := (hc.laws z).prob
  have h : Measurable fun z => (L z).map Subtype.val := by
    refine measurable_on_system generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (by simp)) ?_ ?_
    · simp only [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ,
        measure_univ]
      exact measurable_const
    rintro _ ⟨I,D,hD,rfl⟩
    have hd : ∀ i, MeasurableSet (D i) := fun i => hD i trivial
    have hs := MeasurableSet.pi I.countable_toSet (fun i _ => hd i)
    simp only [Measure.map_apply measurable_subtypeVal hs]
    have he := hc.measured_marginals hd I (I.sup id)
      (fun i hi => Finset.le_sup (f:=id) hi)
    have hv := (Measure.measurable_coe MeasurableSet.univ).comp he
    simpa only [Function.comp_def,Measure.map_apply (obs_meas _) MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ,strip] using hv
  refine Measure.measurable_of_measurable_coe L ?_
  rintro _ ⟨C,hC,rfl⟩
  have hv := (Measure.measurable_coe hC).comp h
  simpa only [Function.comp_def,Measure.map_apply measurable_subtypeVal hC] using hv

#print axioms Canonical.measured_laws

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

variable (bk : BlocksAt W π z h D ρ k)
include bk

omit [ProperSpace X] [BorelSpace X] [CompleteSpace H] in
theorem BlocksAt.split_second (hp : ProjectedMoment ρ π (k z) (h*B) (h*B)) (x : X × ℝ) :
    MemLp (fun w => π (k x w)) 2 ρ ∧
    ‖∫ w, π (k x w) ∂ρ‖ ≤ h*D*‖π (x-z)‖+h*B ∧
    (∫ w, ‖π (k x w)‖^2 ∂ρ) ≤ 2*(h*D*‖π (x-z)‖^2)+2*(h*B) := by
  let f := fun w => π (k x w - k z w)
  let l := fun w => π (k z w)
  have hx : MemLp f 2 ρ := (bk.diff x).sq
  have hz : MemLp l 2 ρ := hp.sq
  have he : (fun w => π (k x w)) = f+l := by
    funext w
    simp [f,l]
  rw [he]
  refine ⟨hx.add hz,?_,?_⟩
  · rw [integral_add' (hx.integrable (by norm_num)) (hz.integrable (by norm_num))]
    exact (norm_add_le _ _).trans (add_le_add (bk.diff x).mean hp.mean)
  have hi := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
  have hj := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have hu := (memLp_two_iff_integrable_sq_norm (hx.add hz).aestronglyMeasurable).mp (hx.add hz)
  simp_rw [show ∀ w, π (k x w) = (f+l) w from fun w => congrFun he w]
  refine (integral_mono hu ((hi.const_mul 2).add (hj.const_mul 2)) ?_).trans ?_
  · intro w
    change ‖f w+l w‖^2 ≤ 2*‖f w‖^2+2*‖l w‖^2
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f w) (l w)) 2,
      sq_nonneg (‖f w‖-‖l w‖)]
  rw [integral_add' (hi.const_mul 2) (hj.const_mul 2),integral_const_mul,
    integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (bk.diff x).bound (by positivity))
    (mul_le_mul_of_nonneg_left hp.bound (by positivity))

omit [ProperSpace X] [BorelSpace X] in
theorem BlocksAt.short_step (hD : 0 ≤ D) (hB : 0 ≤ B) (hp : ProjectedMoment ρ π (k z) (h*B) (h*B)) (x : X × ℝ) :
    Integrable (fun w => ‖π (x+k x w-z)‖^2) ρ ∧
    (∫ w, ‖π (x+k x w-z)‖^2 ∂ρ) ≤ ‖π (x-z)‖^2 + h*(5*D+B)*‖π (x-z)‖^2 + h*(3*B) := by
  obtain ⟨hx,hn,he⟩ := bk.split_second hp x
  have hi := (memLp_const (π (x-z)) (μ:=ρ)).add hx
  have heq (w) : π (x+k x w-z) = π (x-z) + π (k x w) := by
    rw [← map_add,add_sub_right_comm]
  simp_rw [heq]
  refine ⟨(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi,?_⟩
  rw [shift_sq_mean hx]
  have hm := (real_inner_le_norm (π (x-z)) _).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  linarith only [hm,he,mul_nonneg (mul_nonneg h.coe_nonneg hB)
    (sq_nonneg (‖π (x-z)‖-1)),mul_nonneg (mul_nonneg h.coe_nonneg hD)
    (sq_nonneg ‖π (x-z)‖)]

#print axioms BlocksAt.split_second
#print axioms BlocksAt.short_step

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

theorem BlocksAt.short_dilation (bk : BlocksAt W π z h D ρ k)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hp : ProjectedMoment ρ π (k z) (h*B) (h*B))
    (m : ℕ) (hLim : ∀ y, |chainValue W h m g y -
      chainValue W' h m g y| ≤ G*(R+‖π (y-z)‖^2))
    (x : X × ℝ) (he : W.symbol x = W'.symbol x) :
    |chainValue W h (m+1) g x - chainValue W' h (m+1) g x| ≤
      G*Real.exp ((h:ℝ)*(5*D+B))*(R+h*(3*B)+‖π (x-z)‖^2) := by
  have hm : Measurable (fun w => x+k x w) := (bk.meas x).const_add x
  have hi := int_bounded (M:=ρ) ((chain_meas W h m g).comp hm)
    (fun _ => chain_value_bound W h m g _)
  have hj := int_bounded (M:=ρ) ((chain_meas W' h m g).comp hm)
    (fun _ => chain_value_bound W' h m g _)
  obtain ⟨ht,hq⟩ := bk.short_step hD hB hp x
  have hk := (integrable_const (μ:=ρ) R).add ht
  rw [chain_next,chain_next,← Frozen.same_step he,bk.read _ (chain_meas _ _ _ _),
    bk.read _ (chain_meas _ _ _ _)]
  simp only [Function.comp_def] at hi hj
  rw [← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hk.const_mul G)
    (Eventually.of_forall fun _ => hLim _)).trans ?_
  rw [integral_const_mul,integral_add' (integrable_const R) ht,
    integral_const,probReal_univ,one_smul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hG
  refine (add_le_add le_rfl hq).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
  linarith only [show 0 ≤ (h:ℝ)*(5*D+B)*(R+h*(3*B)) by positivity]

theorem BlocksAt.short_transfer (bk : BlocksAt W π z h D ρ k)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hp : ProjectedMoment ρ π (k z) (h*B) (h*B))
    (hπ : ∀ y, ‖y‖ ≤ ‖π y‖)
    (hcap : 2*‖g‖ ≤ G*R^2) (hR : 0 < R)
    (hag : ∀ x, ‖x-z‖ ≤ R → W.symbol x = W'.symbol x) (m : ℕ) (x : X × ℝ) :
    |chainValue W h m g x - chainValue W' h m g x| ≤
      G*Real.exp ((tick h m:ℝ)*(5*D+B))*((tick h m:ℝ)*(3*B)+‖π (x-z)‖^2) := by
  induction m generalizing x with
  | zero =>
    have hh : chainValue W h 0 g x = chainValue W' h 0 g x := rfl
    rw [hh,sub_self,abs_zero]
    positivity
  | succ m ih =>
    by_cases hx : ‖x-z‖ ≤ R
    · have hv := bk.short_dilation hD hB
        (by positivity : 0 ≤ G*Real.exp ((tick h m:ℝ)*(5*D+B)))
        (by positivity : 0 ≤ (tick h m:ℝ)*(3*B)) hp m ih x (hag x hx)
      rw [tick_succ,NNReal.coe_add,add_mul,Real.exp_add]
      apply hv.trans_eq
      ring
    have h1 : 1 ≤ Real.exp ((tick h (m+1):ℝ)*(5*D+B)) :=
      Real.one_le_exp (by positivity)
    refine (abs_sub _ _).trans ((add_le_add
      (chain_value_bound _ _ _ _ _) (chain_value_bound _ _ _ _ _)).trans
      ((show ‖g‖+‖g‖=2*‖g‖ by ring).trans_le (hcap.trans ?_)))
    exact mul_le_mul (le_mul_of_one_le_right hG h1)
      ((pow_le_pow_left₀ hR.le ((le_of_not_ge hx).trans (hπ _)) 2).trans
        (le_add_of_nonneg_left (by positivity))) (by positivity) (by positivity)

#print axioms BlocksAt.short_dilation
#print axioms BlocksAt.short_transfer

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

def RefinedSteps (U : Type*) [MeasurableSpace U] (W : Frozen X) (π : X × ℝ →L[ℝ] H)
    (x : X × ℝ) (B : ℝ) : Prop :=
  ∃ D ≥ 1, ∀ h : ℝ≥0, (h:ℝ) ≤ 1 →
    ∃ ρ : Measure U, IsProbabilityMeasure ρ ∧ ∃ k,
      BlocksAt W π x h D ρ k ∧ ProjectedMoment ρ π (k x) (h*B) (h*B)

def budgetAt (ν : Measure V) (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ)
    (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ) (x : X × ℝ) :=
  max 1 (max ‖π (v x)‖ (‖π (v x)‖^2 + singleCost π ν σ q x))

theorem refined_steps
    (mesh : ∀ r m, 0 < m → ItoPartition μ U ν v σ q a P r m)
    (hl : LipschitzNoise ν π v σ q C) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (e : Axes H n) (hw : ∀ z ξ, W.symbol z ξ = frozenPart ν (v z) (σ z) (q z) ξ)
    (x : X × ℝ) :
    RefinedSteps U W π x (budgetAt ν π v σ q x) := by
  let G := ‖π (v x)‖^2 + singleCost π ν σ q x
  let D := max (max (max 1 C) (C^2+12*C)) (max ‖π (v x)‖ G)
  have h1 : 1 ≤ D := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  refine ⟨D,h1,fun h hh => ?_⟩
  let T := mesh h 1 (by decide)
  let ρ := μ.map (T.w 0)
  have hρ : IsProbabilityMeasure ρ := T.law (by decide)
  have hk : CommonNoise ρ ν (T.k 0) v σ q h := by
    simpa only [Nat.cast_one,div_one] using T.noise 0 (by decide)
  refine ⟨ρ,hρ,T.k 0,⟨hk.inc_law hw,hk.eval,?_,fun y => hk.diff_moment hl hπ e hh
    (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
    (le_max_of_le_left (le_max_right _ _)) y x⟩,?_⟩
  · have hx := hk.projected hl e hh x
    exact ⟨hx.meas,hx.sq,
      hx.mean.trans (mul_le_mul_of_nonneg_left
      (le_max_of_le_right (le_max_left _ _)) h.coe_nonneg),
      hx.bound.trans (mul_le_mul_of_nonneg_left
      (le_max_of_le_right (le_max_right _ _)) h.coe_nonneg)⟩

  have hx := hk.projected hl e hh x
  exact ⟨hx.meas,hx.sq,
    hx.mean.trans (mul_le_mul_of_nonneg_left
      (le_max_of_le_right (le_max_left _ _)) h.coe_nonneg),
    hx.bound.trans (mul_le_mul_of_nonneg_left
      (le_max_of_le_right (le_max_right _ _)) h.coe_nonneg)⟩

def RegularNear (U : Type*) [MeasurableSpace U] (W : Frozen X) (π : X × ℝ →L[ℝ] H) : Prop :=
  ∀ z, ∃ B ≥ 1, ∀ R > 0, ∃ W' : Frozen X,
    (∀ x, ‖x-z‖ ≤ R → W'.symbol x = W.symbol x) ∧
      RegularIncrements U W' π ∧ RefinedSteps U W' π z B

#print axioms refined_steps

end NonLocalLib.Application.H5Path
