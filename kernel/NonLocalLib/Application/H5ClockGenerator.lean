module

public import NonLocalLib.Application.H5ClockProbes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Generator tests, clock continuity and transition laws

Conditional results for (4.1) and (4.2). Assume the stated generator
action on compactly supported C² tests and an explicit representation
by Brownian increments, compensated marks and a finite-rate term.
The required spatial estimate is given in RawMarks.criterion.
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

variable {x : X × ℝ} {g : Phase X} {κ : ℝ}

omit [CompleteSpace H] in
theorem clock_away (hd : SpatialData F ν π σ q J a C) (hi : mixedFinite F)
    (hz : ∀ p, ‖p-z‖ ≤ 3*κ → g p = p.2-z.2)
    (hb : ∀ p, |g p| ≤ B) (hB : 0 ≤ B) (hk : 0 < κ) (hx : ‖x-z‖ ≤ κ) :
    |(∫ u, g (x+u)-g x ∂F.K x.1) - (restValue ν q g x + timeMoment ν q x)| ≤
      (a:ℝ)*(2*B) := by
  let f := fun u => g (x+u)-g x
  have hf : Measurable f := ((map_continuous g).measurable.comp
    (measurable_id.const_add x)).sub_const _
  have hr := rest_int hz hb hB hk hx (hd.raw.measurable x) (hd.raw.square x)
  have hm := hd.first hi x
  have he : f ∘ q x = (fun u => clockRest g x (q x u)) + (fun u => (q x u).2) := by
    ext u
    simp [f,clockRest]
  have hI : Integrable f (ν.map (q x)) :=
    (integrable_map_measure hf.aestronglyMeasurable (hd.raw.measurable x).aemeasurable).mpr
      (by rw [he]; exact hr.add hm)
  have hj := hd.law x
  have hJ (u) : |f u| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (two_mul B).symm)
  have ha := (hd.images x).split (f:=f) (by simp [f]) hI (avg_finite hf hJ)
  have ht : (∫ u, f u ∂ν.map (q x)) = restValue ν q g x + timeMoment ν q x := by
    rw [integral_map (hd.raw.measurable x).aemeasurable hf.aestronglyMeasurable]
    change (∫ u, (f ∘ q x) u ∂ν) = _
    rw [he,integral_add' hr hm]
    rfl
  change |(∫ u, f u ∂F.K x.1) - _| ≤ _
  rw [ha,ht,add_sub_cancel_left,NNReal.smul_def,smul_eq_mul,abs_mul,
    abs_of_nonneg (NNReal.coe_nonneg a)]
  exact mul_le_mul_of_nonneg_left (avg_bound hJ) a.2

omit [CompleteSpace H] in
theorem SpatialData.gamma (hd : SpatialData F ν π σ q J a C)
    (hi : mixedFinite F) (hπ : ∀ y, ‖y‖ ≤ ‖π y‖) :
    Continuous (fun z : X × ℝ => F.γ z.1) := by
  suffices LipschitzWith (NNReal.mk C hd.raw.positive) (fun z : X × ℝ => F.γ z.1) from
    this.continuous
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [← hd.horizontal_time hi x,← hd.horizontal_time hi y]
  exact (norm_snd_le (horizontal F ν q J a x-horizontal F ν q J a y)).trans
    ((hπ _).trans (hd.raw.drift x y))

#print axioms clock_away
#print axioms SpatialData.gamma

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
theorem SpatialData.continuous_clock (hd : SpatialData F ν π σ q J a C) (hi : mixedFinite F)
    (hπ : ∀ y, ‖y‖ ≤ ‖π y‖)
    (hf : ∀ g : Phase X, Test2 g → Continuous (formula F g)) :
    Continuous (timeMoment ν q) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  let B := ε/(16*((a:ℝ)+1))
  have hB : 0 < B := by unfold B; positivity
  have hs : (a:ℝ)*(2*B) < ε/4 := by
    have hb : B * (16*((a:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith [mul_nonneg a.2 hB.le]
  obtain ⟨g,hg,hb,hz⟩ := small_clock z hB
  let κ := B/6
  have hk : 0 < κ := by unfold κ; positivity
  have hz' (x) (hx : ‖x-z‖ ≤ 3*κ) := hz x (hx.trans (by unfold κ; linarith))
  let f := fun x : X × ℝ => formula F g x - F.γ x.1 - restValue ν q g x
  have hu : ContinuousAt f z := ((hf g hg).continuousAt.sub
    (hd.gamma hi hπ).continuousAt).sub (rest_continuous hz' hb hB.le hk hd.raw hπ)
  have hclose (x : X × ℝ) (hx : ‖x-z‖ < κ) : |f x - timeMoment ν q x| < ε/4 := by
    have hc : (⇑g) =ᶠ[𝓝 x] fun t => t.2-z.2 := by
      have hv : x ∈ Metric.ball z κ := by rwa [Metric.mem_ball,dist_eq_norm]
      filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy
      rw [Metric.mem_ball,dist_eq_norm] at hy
      exact hz' y (by linarith)
    unfold f
    rw [read_clock F hc,add_sub_cancel_left,sub_sub]
    exact (clock_away hd hi hz' hb hB.le hk hx.le).trans_lt hs
  have hv := hclose z (by simpa using hk)
  filter_upwards [Metric.ball_mem_nhds z hk,
    Metric.continuousAt_iff'.mp hu (ε/2) (half_pos he)] with x hx hh
  rw [Metric.mem_ball,dist_eq_norm] at hx
  have hx' := hclose x hx
  rw [Real.dist_eq,abs_lt] at hh
  rw [abs_lt] at hx' hv
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms SpatialData.continuous_clock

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

/-- The printed action on compactly supported twice continuously
differentiable functions. No assertion of graph density is needed. -/
def GeneratorTests (A : Action (Phase X)) (F : Coefficients X d) : Prop :=
  ∀ g : Phase X, Test2 g → ∃ u : Phase X, A.Graph g u ∧ ∀ x, u x = formula F g x

omit [BorelSpace X] [ProperSpace X] in
theorem GeneratorTests.read (hs : GeneratorTests A F) :
    PointTests A F ∧ ∀ g : Phase X, Test2 g → Continuous (formula F g) := by
  constructor
  · intro g hg x
    obtain ⟨u,hu,hx⟩ := hs g hg
    rw [← hx x]
    exact ((eval_cont x).tendsto u).comp hu
  intro g hg
  obtain ⟨u,_,hx⟩ := hs g hg
  rw [← funext hx]
  exact map_continuous u

/-- Conditional prediction identities for (4.1) and (4.2). The spatial
drift includes the correction for the cutoff convention. Neither
finite intensity of the compensated marks nor Lipschitz continuity
of the integrated clock correction is required. -/
theorem predictions_of_generator_marks [SFinite du]
    (hr : SpatialData F ν π σ q J a C)
    (hc : Canonical A L)
    (hl : Measurable L) (hs : GeneratorTests A F)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, Nonempty (IntegralSolution μ U ν π (adjusted F ν q J a) σ q a y (L y)))
    (hm : ∀ s, MeasurableSet s → Measurable fun y => F.K y s)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y))
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK F.K) Z) : Predictions L F.K := by
  obtain ⟨ht,hf⟩ := hs.read
  exact predictions_of_continuous_clock hr (hr.continuous_clock hi hπ hf)
    hc hl ht hπ e hS hm hi hj

#print axioms GeneratorTests.read
#print axioms predictions_of_generator_marks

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

-- claim: H5-t4-1@1
/-- A test in the printed spatial drift convention. An estimate on the
net shift of the spatial drift, the specified driving representation and
the generator tests are sufficient. The spatial partitions may differ. -/
theorem predictions_of_offset [SFinite du]
    (hr : RawMarks F ν π σ q J a C) (hb : OffsetBound F ν q J a)
    (hc : Canonical A L)
    (hl : Measurable L) (hs : GeneratorTests A F)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, Nonempty (IntegralSolution μ U ν π (adjusted F ν q J a) σ q a y (L y)))
    (hm : ∀ s, MeasurableSet s → Measurable fun y => F.K y s)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y))
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK F.K) Z) : Predictions L F.K := by
  obtain ⟨_,h⟩ := (hr.criterion hi hπ).mpr hb
  exact predictions_of_generator_marks h hc hl hs hπ e hS hm hi hj

#print axioms predictions_of_offset

end NonLocalLib.Application.H5Path
