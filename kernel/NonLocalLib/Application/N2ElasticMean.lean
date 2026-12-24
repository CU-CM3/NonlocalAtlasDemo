module

public import NonLocalLib.Application.N2ElasticPair
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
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

/-- The signed scalar dilatation using the whole ball and m=d.
Reversing its sign on both sides leaves the bilinear form unchanged. -/
def theta (k : ℝ → ℝ) (r : ℝ) (U : VectorField E) (x : E) :=
  ∫ y in ball x r, weight k r x y * extension U x y

theorem mean_on (s : MeasurableSet Ω) (fin : volume Ω < ⊤) (p : Profile E k) (hr : 0 < r)
    {U : VectorField E} (u : MemLp (strain U r) 2 (momentLaw E k)) :
    let D := ∫ z, strain U r z ∂momentLaw E k
    IntegrableOn (⇑D) Ω ∧ IntegrableOn (theta k r U) Ω ∧
      (∫ x in Ω, D x) = ∫ x in Ω, theta k r U x := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  intro D
  let w : X := indicatorConstLp 2 s fin.ne (1:ℝ)
  have ew : ⇑w =ᵐ[volume] Ω.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  let A := fun t : E × E => Ω.indicator (fun _ => (1:ℝ)) t.1
  have a : Endpoint r A (fun _ => w) :=
    ⟨(measurable_const.indicator s).comp measurable_fst,fun _ => ew⟩
  obtain ⟨i,e⟩ := a.cross (relative hr U) p hr (memLp_const _) u
  let F := productPair k r A (Function.uncurry (extension U))
  have slice (x : E) : (∫ y, F (x,y)) = Ω.indicator (theta k r U) x := by
    by_cases hx : x ∈ Ω
    · simp only [F,productPair,A,indicator_of_mem hx,one_mul,Function.uncurry,theta]
      exact neighbor p hr x (extension U x)
    · simp [F,productPair,A,hx]
  have left : Integrable (Ω.indicator ⇑D) := by
    apply ((Lp.memLp w).integrable_mul (Lp.memLp D)).congr
    filter_upwards [ew] with x b
    by_cases hx : x ∈ Ω <;> simp [b,hx]
  have right : Integrable (Ω.indicator (theta k r U)) :=
    i.integral_prod_left.congr (Eventually.of_forall slice)
  refine ⟨(integrable_indicator_iff s).mp left,(integrable_indicator_iff s).mp right,?_⟩
  calc
    _ = ⟪w,D⟫ := by
      rw [L2.inner_def,← integral_indicator s]
      apply integral_congr_ae
      filter_upwards [ew] with x b
      by_cases hx : x ∈ Ω <;> simp [b,hx]
    _ = ∫ t, F t ∂volume.prod volume := by
      rw [e,integral_inner (u.integrable (by norm_num))]
    _ = _ := by
      rw [integral_prod _ i,← integral_indicator s]
      exact integral_congr_ae (Eventually.of_forall slice)

/-- Identify the Bochner integral of L² slices with the scalar field
defined by integrating relative extension at each center. -/
theorem mean_value (p : Profile E k) (hr : 0 < r)
    {U : VectorField E} (u : MemLp (strain U r) 2 (momentLaw E k)) :
    ⇑(∫ z, strain U r z ∂momentLaw E k) =ᵐ[volume] theta k r U :=
  ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ s fin => (mean_on s fin p hr u).1)
    (fun _ s fin => (mean_on s fin p hr u).2.1)
    (fun _ s fin => (mean_on s fin p hr u).2.2)

/-- Full-neighborhood, linear isotropic form in the original endpoints.
The first multiplier uses the weighted volume m=d. -/
def bondForm (Ω : Set E) (k : ℝ → ℝ) (K α : E → ℝ) (r : ℝ) (U V : VectorField E) :=
  (∫ x in Ω, (K x - α x / finrank ℝ E) * (theta k r U x * theta k r V x)) +
  ∫ x in Ω, α x * ∫ y in ball x r, weight k r x y *
    (extension U x y * extension V x y)

theorem bond_form (s : MeasurableSet Ω) (p : Profile E k) (hr : 0 < r)
    {K α : E → ℝ} (h : Coeff Ω K α) {U V : VectorField E}
    (u : MemLp (strain U r) 2 (momentLaw E k)) (v : MemLp (strain V r) 2 (momentLaw E k)) :
    action k (dilatation Ω K α) (material Ω α) (strain U r) (strain V r) =
    bondForm Ω k K α r U V := by
  unfold action dilatation bondForm
  rw [weighted_integral s p hr h.shear h.shear_bound u v]
  exact congrArg (fun z => z + _) (weight_pair s (h.bulk.sub (h.shear.div_const _))
    h.bulk_shift_bound _ _ _ _ (mean_value p hr u) (mean_value p hr v))

end

#print axioms bond_form

end Elastic

end NonLocalLib.Application.N2
