module

public import NonLocalLib.Kernel.InverseClock

/-!
# H6: occupation under an independent inverse subordinator

Z.-Q. Chen, author manuscript of March 5, 2017, Theorem 3.1, PDF p. 12.
https://sites.math.washington.edu/~zchen/fractional-time.pdf
SHA-256 404a71348e24122894eac0535efd22332d16005271b3bacab3663b7e2b380fed.

We identify survival at a time t directly by strict passage. In particular
a pathwise equality between the new exit time and the value of a clock
at a jump is not used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H6
open NonLocalLib.Kernel.InverseClock MeasureTheory Set
open scoped ENNReal

variable {E : Type*} {S : ℝ → ℝ} {D : Set E} {r t : ℝ} {X : ℝ → E}

def exitTime (D : Set E) (X : ℝ → E) : ℝ := sInf {s | 0 < s ∧ X s ∉ D}

structure Leaves (D : Set E) (X : ℝ → E) (r : ℝ) : Prop where
  positive : 0 < r
  before : ∀ s ∈ Ioo 0 r, X s ∈ D
  outside : X r ∉ D

theorem Leaves.exit_eq (h : Leaves D X r) : exitTime D X = r := by
  have hr : r ∈ {s | 0 < s ∧ X s ∉ D} := ⟨h.positive, h.outside⟩
  exact le_antisymm (csInf_le ⟨0, fun _ hy => hy.1.le⟩ hr)
    (le_csInf ⟨_, hr⟩ (fun s hs => le_of_not_gt fun hlt => hs.2 (h.before s ⟨hs.1, hlt⟩)))

theorem reaches (h : Path S) (hr : 0 < r) : inverse S (S r) = r := by
  refine le_antisymm ((h.inverse_le_iff hr.le).mpr le_rfl) ?_
  have hn := h.inverse_nonneg (S r)
  exact le_of_not_gt fun hlt => (h.rising hn hr.le hlt).not_ge
    ((h.inverse_le_iff hn).mp le_rfl)

/-- The inverse clock cannot skip the first exit. Even if the original
trajectory re-enters the region, survival up to t only tests the initial
interval of the trajectory. -/
theorem survival (h : Path S) (hx : Leaves D X r) (ht : 0 < t) :
    t < exitTime D (X ∘ inverse S) ↔ inverse S t < r := by
  let A := {s | 0 < s ∧ X (inverse S s) ∉ D}
  have hr := hx.positive
  have hs : 0 < S r := h.start ▸ h.rising le_rfl hr.le hr
  have hA : S r ∈ A := ⟨hs, by rw [reaches h hr]; exact hx.outside⟩
  have hbb : BddBelow A := ⟨0, fun _ hy => hy.1.le⟩
  change t < sInf A ↔ _
  constructor
  · intro he
    have ht' := he.trans_le (csInf_le hbb hA)
    refine lt_of_le_of_ne ((h.inverse_le_iff hr.le).mpr ht'.le) ?_
    intro htau
    have hmem : t ∈ A := ⟨ht, by rw [htau]; exact hx.outside⟩
    exact he.not_ge (csInf_le hbb hmem)
  · intro he
    obtain ⟨s, hs₁, hs₂⟩ := exists_between he
    have hn := h.inverse_nonneg t
    have hs' := hn.trans hs₁.le
    have ht' : t < S s := ((h.inverse_le_iff hn).mp le_rfl).trans_lt (h.rising hn hs' hs₁)
    refine ht'.trans_le (le_csInf ⟨_, hA⟩ (fun a ha => ?_))
    apply le_of_not_gt
    intro hlt
    exact ha.2 (hx.before _ ⟨h.inverse_pos ha.1,
      ((h.inverse_le_iff hs').mpr hlt.le).trans_lt hs₂⟩)

variable [MeasurableSpace E] {f : E → ℝ≥0∞}

omit [MeasurableSpace E] in
theorem pathwise (h : Path S) (hx : Leaves D X r) (f : E → ℝ≥0∞) :
    (∫⁻ t in Ioo 0 (exitTime D (X ∘ inverse S)), f (X (inverse S t))) =
      ∫⁻ t, (Iio r).indicator (f ∘ X) (inverse S t) ∂time := by
  rw [← lintegral_indicator measurableSet_Ioo]
  unfold time
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · simp [indicator, ht, survival h hx ht]
  · simp [indicator, ht]

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} {Q : Measure W} {U : Ω → ℝ → ℝ} {m : ℝ≥0∞}

/-- Nonnegative observables permit an exact occupation identity without
a boundedness assumption on f. -/
theorem for_trajectory (a : Model P U m) (hx : Leaves D X r) (hX : Measurable X)
    (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ t in Ioo 0 (exitTime D (X ∘ inverse (U ω))),
      f (X (inverse (U ω) t)) ∂volume ∂P) =
      m * ∫⁻ r in Ioo 0 (exitTime D X), f (X r) := by
  simp_rw [fun ω => pathwise (a.paths ω) hx f]
  rw [a.average ((hf.comp hX).indicator measurableSet_Iio),
    lintegral_indicator measurableSet_Iio, time, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, hx.exit_eq]
  rfl

-- claim: H6-t3-1@1
/-- Occupation identity for all nonnegative measurable observables, with
independence modeled by a product law. Assumes measurable trajectories,
finite positive attained first exits and a measurable family of strictly
increasing right-continuous unbounded clocks starting at zero, stationary
increments in law, and finite mean at time one. Both exit times are infima. The proof derives survival
under the inverse clock and its averaged occupation measure. It does not
construct the processes from their generators, identify the mean with the
Laplace exponent derivative, or treat infinite mean or infinite exits. -/
theorem occupation [IsProbabilityMeasure P] {Y : W → ℝ → E} {τ : W → ℝ}
    (hp : ∀ ω, Path (U ω)) (hU : ∀ r ≥ 0, Measurable (fun ω => U ω r))
    (hstat : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      P.map (fun ω => U ω (s+t) - U ω s) = P.map (fun ω => U ω t))
    (hfin : (∫⁻ ω, ENNReal.ofReal (U ω 1) ∂P) ≠ ∞)
    (hY : Measurable (Function.uncurry Y)) (hτ : Measurable τ)
    (hl : ∀ w, Leaves D (Y w) (τ w)) (hf : Measurable f) (Q : Measure W) :
    (∫⁻ p : W × Ω, ∫⁻ t in Ioo 0 (exitTime D (Y p.1 ∘ inverse (U p.2))),
      f (Y p.1 (inverse (U p.2) t)) ∂volume ∂Q.prod P) =
      (∫⁻ ω, ENNReal.ofReal (U ω 1) ∂P) * ∫⁻ w, ∫⁻ r in Ioo 0 (exitTime D (Y w)), f (Y w r) ∂volume ∂Q := by
  have a := Model.of_stationary hp hU hstat hfin
  let Z := fun p : (W × Ω) × ℝ => inverse (U p.1.2) p.2
  have hz : Measurable Z := a.read_measurable.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hw : Measurable (fun p : (W × Ω) × ℝ => p.1.1) := measurable_fst.comp measurable_fst
  have hF : Measurable (fun p : (W × Ω) × ℝ =>
      (Iio (τ p.1.1)).indicator (f ∘ Y p.1.1) (Z p)) := by
    have hi := (hf.comp (hY.comp (hw.prodMk hz))).indicator (measurableSet_lt hz (hτ.comp hw))
    exact hi
  have hs : Measurable (fun p : W × Ω => ∫⁻ t in Ioo 0
      (exitTime D (Y p.1 ∘ inverse (U p.2))), f (Y p.1 (inverse (U p.2) t))) := by
    simp_rw [fun p : W × Ω => pathwise (a.paths p.2) (hl p.1) f]
    exact hF.lintegral_prod_right' (ν := time)
  rw [lintegral_prod _ hs.aemeasurable, ← lintegral_const_mul' _ _ a.finite]
  apply lintegral_congr
  intro w
  exact for_trajectory a (hl w) (hY.comp (measurable_const.prodMk measurable_id)) hf

#print axioms occupation

end NonLocalLib.Application.H6
