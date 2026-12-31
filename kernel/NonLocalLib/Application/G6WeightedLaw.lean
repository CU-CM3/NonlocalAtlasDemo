module

public import NonLocalLib.Application.G6PairEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, comparison of the density and Lebesgue measures
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}

theorem Region.regular (h : Region D μ ρ a b) : ∃ κ, Regular D D κ := by
  obtain ⟨t,e,ht,hcov,hLip⟩ :=
    h.boundary.finite_cover rfl h.domain h.connected.nonempty h.bounded
  have hd := density_control h.law h.bounded h.lower h.pos h.bounds
  obtain ⟨l,u,L,hW⟩ := charts_windows rfl hcov hLip hd
    h.lower h.pos h.concentrated h.bounded
  let c := min (1/2:ℝ) L
  have hp := hW.bound
  have hl := hW.lower
  have hb := h.pos
  have hc : 0 < c := by unfold c; positivity
  refine ⟨l / (2*L)^finrank ℝ E * c^finrank ℝ E / b,h.domain.measurableSet,
    h.domain.measurableSet,h.bounded,Subset.rfl,by positivity,?_⟩
  intro x hx R hR
  have hm : c*R ≤ L := (mul_le_of_le_one_right hc.le hR.2).trans (min_le_right _ _)
  have hs : c*R ≤ R/2 := by
    have := mul_le_mul_of_nonneg_right (show c ≤ 1/2 from min_le_left _ _) hR.1.le
    linarith
  have h1 := chart_mass hW hx (mul_pos hc hR.1) hm
  have h2 : μ.real (ball x (c*R)) ≤ μ.real (D ∩ ball x (R/2)) := by
    have he : μ (ball x (c*R)) = μ (D ∩ ball x (c*R)) := by
      apply measure_congr
      filter_upwards [h.concentrated] with y hy
      simp [hy]
    rw [Measure.real,he]
    exact measureReal_mono (inter_subset_inter Subset.rfl (ball_subset_ball hs))
  have h3 := (hd (D ∩ ball x (R/2)) (h.domain.measurableSet.inter measurableSet_ball)
    inter_subset_left).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hb).mpr
  rw [mul_comm _ b]
  rw [mul_pow c R,← mul_assoc] at h1
  exact h1.trans (h2.trans h3)

#print axioms Region.regular

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}

/-- Choose measurable representatives and use zero off D when taking
translations. No Dirichlet condition is imposed at the boundary. -/
def rep (D : Set E) (μ : Measure E) (u : E → ℝ) :=
  D.indicator (if h : AEStronglyMeasurable u μ then h.mk u else 0)

omit [IsProbabilityMeasure μ] in
theorem Region.rep_meas (h : Region D μ ρ a b) (hu : MemLp u 2 μ) :
    Measurable (rep D μ u) := by
  rw [rep,dite_eq_left hu.aestronglyMeasurable]
  exact hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator h.domain.measurableSet

omit [IsProbabilityMeasure μ] in
theorem Region.rep_eq (h : Region D μ ρ a b) (hu : MemLp u 2 μ) :
    rep D μ u =ᵐ[μ] u := by
  rw [rep,dite_eq_left hu.aestronglyMeasurable]
  filter_upwards [h.concentrated,hu.aestronglyMeasurable.ae_eq_mk] with x hx he
  rw [indicator_of_mem hx,he]

omit [NormedAddCommGroup E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E]
    [IsProbabilityMeasure μ] in
theorem rep_off (μ : Measure E) (u : E → ℝ) {x : E} (hx : x ∉ D) :
    rep D μ u x = 0 := indicator_of_notMem hx _

omit [IsProbabilityMeasure μ] in
theorem Region.density_nn (h : Region D μ ρ a b) (x : E) : 0 ≤ D.indicator ρ x :=
  indicator_nonneg (fun _ hx => h.lower.le.trans (h.limits _ hx).1) _

omit [IsProbabilityMeasure μ] in
theorem Region.average (h : Region D μ ρ a b) (u : E → ℝ) :
    (∫ x, u x ∂μ) = ∫ x, D.indicator ρ x * u x := by
  rw [h.law,integral_withDensity_eq_integral_toReal_smul
    h.cut.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.density_nn _),smul_eq_mul]

theorem weighted_int {X : Type*} [MeasurableSpace X] {m : Measure X} {p : X → ℝ}
    {f : X → ℝ} (hp : Measurable p) (hn : ∀ x, 0 ≤ p x) :
    Integrable f (m.withDensity fun x => ENNReal.ofReal (p x)) ↔
      Integrable (fun x => p x * f x) m := by
  simpa only [ENNReal.ofReal,Real.coe_toNNReal _ (hn _),smul_eq_mul] using
    (integrable_withDensity_iff_integrable_coe_smul (μ:=m) (g:=f) hp.real_toNNReal)

omit [IsProbabilityMeasure μ] in
theorem Region.weighted (h : Region D μ ρ a b) {f : E → ℝ} :
    Integrable f μ ↔ Integrable (fun x => D.indicator ρ x * f x) volume := by
  rw [h.law]
  exact weighted_int h.cut h.density_nn

omit [IsProbabilityMeasure μ] in
theorem Region.square (h : Region D μ ρ a b) (hu : MemLp u 2 μ) :
    Square (rep D μ u) := by
  have hm := h.rep_meas hu
  have hv : MemLp (rep D μ u) 2 μ := hu.ae_eq (h.rep_eq hu).symm
  refine ⟨hm,((h.weighted.mp hv.integrable_sq).const_mul a⁻¹).mono'
    (hm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,le_inv_mul_iff₀ h.lower]
    exact mul_le_mul_of_nonneg_right (h.limits _ hx).1 (sq_nonneg _)
  simp [rep_off μ u hx]

#print axioms Region.rep_meas
#print axioms Region.rep_eq
#print axioms rep_off
#print axioms Region.density_nn
#print axioms Region.average
#print axioms weighted_int
#print axioms Region.weighted
#print axioms Region.square

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
open scoped RealInnerProductSpace

omit [IsProbabilityMeasure μ] in
theorem Region.upper (h : Region D μ ρ a b) (x : E) : D.indicator ρ x ≤ b := by
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    exact (h.limits x hx).2
  rw [indicator_of_notMem hx]
  exact h.pos.le

omit [IsProbabilityMeasure μ] in
theorem Region.from_volume (h : Region D μ ρ a b) (hu : Square u) :
    MemLp u 2 μ ∧ (∫ x, u x^2 ∂μ) ≤ b*(∫ x, u x^2) := by
  have hi : ∀ᵐ x ∂volume, ‖D.indicator ρ x * (u x)^2‖ ≤ b*(u x)^2 := by
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (h.density_nn _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (h.upper x) (sq_nonneg _)
  have hj := (hu.finite.const_mul b).mono'
    (h.cut.mul (hu.measurable.pow_const 2)).aestronglyMeasurable hi
  refine ⟨(memLp_two_iff_integrable_sq hu.measurable.aestronglyMeasurable).mpr
    (h.weighted.mpr hj),?_⟩
  rw [h.average,← integral_const_mul]
  exact integral_mono hj (hu.finite.const_mul b) (fun x =>
    mul_le_mul_of_nonneg_right (h.upper x) (sq_nonneg _))

omit [IsProbabilityMeasure μ] in
theorem Region.to_volume (h : Region D μ ρ a b) (hu : Square u)
    (ho : ∀ x ∉ D, u x = 0) :
    (∫ x, u x^2) ≤ a⁻¹ * (∫ x, u x^2 ∂μ) := by
  have hi := h.weighted.mp (h.from_volume hu).1.integrable_sq
  rw [h.average,← integral_const_mul]
  refine integral_mono hu.finite (hi.const_mul _) (fun x => ?_)
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,le_inv_mul_iff₀ h.lower]
    exact mul_le_mul_of_nonneg_right (h.limits _ hx).1 (sq_nonneg _)
  simp [ho x hx]

omit [IsProbabilityMeasure μ] in
theorem Region.error_back (h : Region D μ ρ a b) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, (rep D μ u x - rep D μ v x)^2) ≤ a⁻¹ * error μ 2 u v := by
  have ht := h.to_volume ((h.square hu).sub (h.square hv))
    (fun x hx => by simp [rep_off μ _ hx])
  refine ht.trans_eq ?_
  apply congrArg (a⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards [h.rep_eq hu,h.rep_eq hv] with x h1 h2
  simp [h1,h2,Real.norm_eq_abs]

omit [IsProbabilityMeasure μ] in
theorem Region.error_forward (h : Region D μ ρ a b) (hu : MemLp u 2 μ) (hv : Square v) :
    error μ 2 u v ≤ b * dist (h.square hu).asLp hv.asLp ^ 2 := by
  rw [NonLocalLib.Kernel.BondScale.dist_sq]
  refine le_trans (le_of_eq ?_) (h.from_volume ((h.square hu).sub hv)).2
  apply integral_congr_ae
  filter_upwards [h.rep_eq hu] with x hx
  simp [hx,Real.norm_eq_abs]

#print axioms Region.upper
#print axioms Region.from_volume
#print axioms Region.to_volume
#print axioms Region.error_back
#print axioms Region.error_forward

end NonLocalLib.Application.G6.Physical
