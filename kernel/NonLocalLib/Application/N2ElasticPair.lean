module

public import NonLocalLib.Application.N2ElasticPhysical
public import NonLocalLib.Application.N2ElasticMaterials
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

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

omit [Nontrivial E] in
section

local notation "P" => (Measure.prod volume volume : Measure (E × E))

variable {F G : E × E → ℝ} {g q : E → Lp ℝ 2 (volume : Measure E)}

def productPair (k : ℝ → ℝ) (r : ℝ) (F G : E × E → ℝ) (t : E × E) :=
  weight k r t.1 t.2 * (F t * G t)

theorem Endpoint.cross (a : Endpoint r F g) (b : Endpoint r G q) (p : Profile E k)
    (hr : 0 < r) (u : MemLp g 2 (momentLaw E k)) (v : MemLp q 2 (momentLaw E k)) :
    Integrable (productPair k r F G) P ∧
    (∫ t, productPair k r F G t ∂P) = ∫ z, ⟪g z,q z⟫ ∂momentLaw E k := by
  have i := (a.sq_iff p hr).mpr
    ((memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u)
  have j := (b.sq_iff p hr).mpr
    ((memLp_two_iff_integrable_sq_norm v.aestronglyMeasurable).mp v)
  have m : Measurable (productPair k r F G) :=
    (weight_meas p r).mul (a.measurable.mul b.measurable)
  have l : Integrable (productPair k r F G) P := by
    apply (i.add j).mono' m.aestronglyMeasurable
    filter_upwards with t
    rw [productPair,Pi.add_apply,← mul_add,norm_mul,
      Real.norm_of_nonneg (weight_nonneg p hr _ _),Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg p hr _ _)
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (F t + G t),sq_nonneg (F t - G t)]
  refine ⟨l,(orbit_integral l).trans (rescale p hr ?_)⟩
  intro z
  simp only [orbit,productPair,translated_weight hr,integral_const_mul,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [a.slice z,b.slice z] with x h₁ h₂
  rw [h₁,h₂,Real.inner_apply,mul_comm]

theorem Endpoint.restrict (a : Endpoint r F g) (s : MeasurableSet Ω) :
    Endpoint r (fun t => if t.1 ∈ Ω then F t else 0) (fun z => mask s (g z)) := by
  refine ⟨Measurable.ite (measurable_fst s) a.measurable measurable_const,?_⟩
  intro z
  filter_upwards [a.slice z, mask_ae s (g z)] with x h₁ h₂
  by_cases hx : x ∈ Ω <;> simp [h₁,h₂,hx]

theorem restricted_iff (s : MeasurableSet Ω) (p : Profile E k) (hr : 0 < r)
    (U : VectorField E) :
    Integrable (fun t : E × E => if t.1 ∈ Ω then squarePair k r U t else 0) P ↔
      Integrable (fun z => ‖mask s (strain U r z)‖ ^ 2) (momentLaw E k) := by
  rw [← ((relative hr U).restrict s).sq_iff p hr]
  apply integrable_congr
  filter_upwards with t
  by_cases b : t.1 ∈ Ω <;> simp [b,squarePair,Function.uncurry]

/-- The unit sphere cutoff carries no mass at any positive horizon. -/
theorem neighbor (p : Profile E k) (hr : 0 < r) (x : E) (F : E → ℝ) :
    (∫ y, weight k r x y * F y) = ∫ y in ball x r, weight k r x y * F y := by
  rw [← integral_indicator measurableSet_ball]
  have no : ∀ᵐ y ∂(volume : Measure E), dist y x ≠ r := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact Measure.addHaar_sphere_of_ne_zero volume x hr.ne'
  apply integral_congr_ae
  filter_upwards [no] with y h
  rcases lt_or_gt_of_ne h with near | far
  · rw [indicator_of_mem (mem_ball.mpr near)]
  · rw [indicator_of_notMem (mt mem_ball.mp far.not_gt)]
    rw [dist_eq_norm] at far
    simp [weight,scaled,p.cutoff _ ((one_lt_div hr).mpr far)]

/-- The scaled weighted volume m(x) is d even at the boundary because
the inner integration is over the full neighborhood. -/
theorem weighted_volume (p : Profile E k) (hr : 0 < r) (x : E) :
    (∫ y in ball x r, weight k r x y) = (finrank ℝ E : ℝ) := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  have e := neighbor p hr x (fun _ => (1:ℝ))
  simp only [mul_one] at e
  rw [← e,← integral_add_left_eq_self _ x]
  have b := rescale p hr (F:= fun z => weight k r x (x+z)) (G:=fun _ => (1:ℝ))
    (fun z => by rw [translated_weight hr,mul_one])
  simpa only [integral_const,moment_total p,smul_eq_mul,mul_one] using b

variable {α : E → ℝ}

theorem Endpoint.weighted (a : Endpoint r F g) (s : MeasurableSet Ω)
    (m : Measurable α) (b : ∃ C : ℝ, ∀ x ∈ Ω, |α x| ≤ C) :
    Endpoint r (fun t => if t.1 ∈ Ω then α t.1 * F t else 0) (fun z => material Ω α (g z)) := by
  refine ⟨Measurable.ite (measurable_fst s)
    ((m.comp measurable_fst).mul a.measurable) measurable_const,?_⟩
  intro z
  filter_upwards [a.slice z, material_ae s m b (g z)] with x h₁ h₂
  by_cases hx : x ∈ Ω <;> simp [h₁,h₂,hx]

theorem weighted_integral (s : MeasurableSet Ω) (p : Profile E k) (hr : 0 < r)
    (m : Measurable α) (b : ∃ C : ℝ, ∀ x ∈ Ω, |α x| ≤ C)
    {U V : VectorField E} (u : MemLp (strain U r) 2 (momentLaw E k))
    (v : MemLp (strain V r) 2 (momentLaw E k)) :
    (∫ z, ⟪strain U r z,material Ω α (strain V r z)⟫ ∂momentLaw E k) =
      ∫ x in Ω, α x * ∫ y in ball x r, weight k r x y *
        (extension U x y * extension V x y) := by
  have l : MemLp (fun z => material Ω α (strain V r z)) 2 (momentLaw E k) :=
    (material Ω α).comp_memLp' v
  obtain ⟨i,e⟩ := (relative hr U).cross ((relative hr V).weighted s m b) p hr u l
  rw [← e,integral_prod _ i,← integral_indicator s]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx,← neighbor p hr x (fun y => extension U x y * extension V x y),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [productPair,Function.uncurry,ite_eq_left hx]
    ring
  · simp [hx,productPair]

end

#print axioms weighted_integral

end Elastic

end NonLocalLib.Application.N2
