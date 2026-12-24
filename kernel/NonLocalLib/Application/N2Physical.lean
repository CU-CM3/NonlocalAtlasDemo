module

public import NonLocalLib.Application.N2Weak
public import NonLocalLib.Application.N2Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)

/-- Diagonal integrand of (3.7), in the original variables (x,y). -/
def horizon (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) (z : E × E) :=
  if z.1 ∈ Ω ∧ z.2 ∈ ball z.1 δ then
    k (‖z.2 - z.1‖ / δ) / δ ^ (finrank ℝ E + 2) * (u z.2 - u z.1) ^ 2
  else 0

/-- Sδ represented by measurable zero extensions. Requiring integrability
of the nonnegative two-point integrand means finiteness of the energy. -/
structure Physical (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) : Prop where
  square : Square u
  outside : ∀ x ∉ Ω, u x = 0
  finite : Integrable (horizon Ω k δ u) ν

omit [Nontrivial E] in
theorem horizon_iff (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    (hu : Square u) :
    Integrable (horizon Ω k δ u) ν ↔ Integrable (paired Ω k δ u u) ν := by
  have shear : MeasurePreserving (fun z : E × E => (z.2, z.2 + z.1)) ν ν :=
    measurePreserving_prod_add_swap volume volume
  have m : Measurable (horizon Ω k δ u) := by
    have within : MeasurableSet {z : E × E | z.1 ∈ Ω ∧ z.2 ∈ ball z.1 δ} :=
      (measurable_fst s).inter
        (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    exact Measurable.ite within
      (((p.measurable.comp ((measurable_snd.sub measurable_fst).norm.div_const δ)).div_const
        (δ ^ (finrank ℝ E + 2))).mul (((hu.measurable.comp measurable_snd).sub
        (hu.measurable.comp measurable_fst)).pow_const (2 : ℕ))) measurable_const
  rw [← shear.integrable_comp m.aestronglyMeasurable]
  have no : ∀ᵐ z ∂(volume : Measure E), ‖z‖ ≠ δ := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    simpa only [sphere, dist_zero_right] using
      Measure.addHaar_sphere_of_ne_zero volume (0 : E) h.ne'
  apply integrable_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae no] with z hz
  change ‖z.1‖ ≠ δ at hz
  have d : dist (z.2 + z.1) z.2 = ‖z.1‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  rcases lt_or_gt_of_ne hz with near | far
  · by_cases hx : z.2 ∈ Ω <;>
      simp [horizon, mem_ball, d, near, paired, starts, hx, gradient_product p h,
        increment, scaled, sq]
  · by_cases hx : z.2 ∈ Ω <;>
      simp [horizon, mem_ball, d, far.not_gt, paired, starts, hx, gradient_product p h,
        scaled, p.cutoff _ ((one_lt_div h).mpr far)]

theorem physical_iff (s : MeasurableSet Ω) (p : Profile E k)
    (mono : AntitoneOn k (Ioc 0 1)) (h : 0 < δ) :
    Physical Ω k δ u ↔ Trial Ω k δ u := by
  constructor
  · intro hu
    refine ⟨hu.square, hu.outside, ?_⟩
    apply ((horizon_iff s p h hu.square).mp hu.finite).integral_prod_left.congr
    filter_upwards with z
    rw [density, source, ← integral_const_mul, ← integral_indicator s]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ω <;> simp [paired, starts, hx, gradient_product p h, increment, sq]
  · intro hu
    obtain ⟨a, c, core⟩ := core_of_profile p mono
    have f := ((trial_iff core s p h).mp hu).finite
    exact ⟨hu.square, hu.outside, (horizon_iff s p h hu.square).mpr
      (paired_integrable s p h hu.square hu.square f f)⟩

omit [Nontrivial E] in
theorem collar_norm {D : Set E} (m : MeasurableSet D) (subset : Ω ⊆ D)
    (hu : Square u) (off : ∀ x ∉ Ω, u x = 0) :
    lpNorm u 2 (volume.restrict D) ^ 2 = mass u := by
  have same : D.indicator u = u := by
    ext x
    by_cases hx : x ∈ D
    · exact indicator_of_mem hx u
    · exact (indicator_of_notMem hx u).trans (off x (mt (@subset x) hx)).symm
  rw [← hu.norm_sq, Square.asLp, Lp.norm_toLp, ← toReal_eLpNorm,
    ← eLpNorm_indicator_eq_eLpNorm_restrict m.nullMeasurableSet, same]

-- claim: N2-lemma-3-2@1
/-- N2 Lemma 3.2, p. 1651. The constant works for every measurable collar
containing Ω, including Ωδ. The finite energy hypothesis is on the actual
ball integral (3.7), and the left hand side is the squared restricted L² norm. -/
theorem physicalPoincare (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ D, MeasurableSet D → Ω ⊆ D →
      ∀ u, Physical Ω k δ u →
        lpNorm u 2 (volume.restrict D) ^ 2 ≤ C * sourceBilinear Ω k δ u u := by
  obtain ⟨C, pos, est⟩ := volumePoincare o bounded p mono
  refine ⟨C, pos, fun δ h D m sub u hu => ?_⟩
  rw [collar_norm m sub hu.square hu.outside, SourceForm.diagonal]
  exact est δ h u hu.square hu.outside ((physical_iff o.measurableSet p mono h.1).mp hu).finite

#print axioms physicalPoincare

end NonLocalLib.Application.N2
