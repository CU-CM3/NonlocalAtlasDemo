module

public import NonLocalLib.Application.N2ElasticCoordinates
import Mathlib.Tactic.FieldSimp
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

def orbit (F : E × E → ℝ) (z : E) := ∫ x : E, F (x,x+z)

theorem rescale_iff (p : Profile E k) (hr : 0 < r) {F G : E → ℝ}
    (eq : ∀ z, F (r • z) = k ‖z‖ * ‖z‖ ^ 2 / r ^ finrank ℝ E * G z) :
    Integrable G (momentLaw E k) ↔ Integrable F := by
  rw [law_integrable p]
  constructor
  · intro i
    apply ((i.div_const (r ^ finrank ℝ E)).comp_smul (inv_ne_zero hr.ne')).congr
    filter_upwards with z
    have t := eq (r⁻¹ • z)
    rw [smul_inv_smul₀ hr.ne'] at t
    rw [t]
    ring
  · intro i
    apply ((i.comp_smul hr.ne').mul_const (r ^ finrank ℝ E)).congr
    filter_upwards with z
    rw [eq]
    field_simp

theorem rescale (p : Profile E k) (hr : 0 < r) {F G : E → ℝ}
    (eq : ∀ z, F (r • z) = k ‖z‖ * ‖z‖ ^ 2 / r ^ finrank ℝ E * G z) :
    (∫ z, F z) = ∫ z, G z ∂momentLaw E k := by
  have t := Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le)
  simp_rw [eq,div_mul_eq_mul_div] at t
  rw [integral_div, smul_eq_mul] at t
  rw [law_integral p]
  field_simp at t
  exact t.symm

theorem orbit_integral {F : E × E → ℝ} (i : Integrable F P) :
    (∫ t, F t ∂P) = ∫ z, orbit F z := by
  have m : MeasurePreserving (fun t : E × E => (t.2,t.2+t.1)) P P :=
    measurePreserving_prod_add_swap volume volume
  have emb := m.measurable.measurableEmbedding (by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,b⟩ := h
    rw [add_left_cancel b])
  have h : Integrable (fun t : E × E => F (t.2,t.2+t.1)) P :=
    (m.integrable_comp i.aestronglyMeasurable).mpr i
  rw [← m.integral_comp emb]
  exact integral_prod _ h

theorem orbit_iff {F : E × E → ℝ} (m : Measurable F) (pos : ∀ t, 0 ≤ F t)
    (i : ∀ z, Integrable (fun x => F (x,x+z))) :
    Integrable F P ↔ Integrable (orbit F) := by
  have s : MeasurePreserving (fun t : E × E => (t.2,t.2+t.1)) P P :=
    measurePreserving_prod_add_swap volume volume
  rw [← s.integrable_comp m.aestronglyMeasurable,
    integrable_prod_iff (m.comp s.measurable).aestronglyMeasurable]
  simp only [Function.comp_apply,Real.norm_of_nonneg (pos _)]
  exact and_iff_right (Eventually.of_forall i)

def squarePair (k : ℝ → ℝ) (r : ℝ) (U : VectorField E) (t : E × E) :=
  weight k r t.1 t.2 * extension U t.1 t.2 ^ 2

theorem weight_nonneg (p : Profile E k) (hr : 0 < r) (x y : E) : 0 ≤ weight k r x y := by
  rw [weight,scaled]
  exact mul_nonneg (div_nonneg (p.nonneg _ (by positivity)) (by positivity)) (sq_nonneg _)

/-- A field on bonds in endpoint coordinates and its L² slice at each
rescaled displacement.  This permits changing variables before or after
taking angular averages, with consistent representatives. -/
structure Endpoint (r : ℝ) (F : E × E → ℝ) (g : E → X) : Prop where
  measurable : Measurable F
  slice : ∀ z, ⇑(g z) =ᵐ[volume] fun x => F (x,x+r • z)

variable {F G : E × E → ℝ} {g q : E → Lp ℝ 2 (volume : Measure E)}

theorem relative (hr : 0 < r) (U : VectorField E) :
    Endpoint r (Function.uncurry (extension U)) (strain U r) :=
  ⟨extension_meas _,strain_value hr _⟩

theorem constant (r : ℝ) (u : X) : Endpoint r (fun t : E × E => u t.1) (fun _ => u) :=
  ⟨(Lp.stronglyMeasurable u).measurable.comp measurable_fst,fun _ => EventuallyEq.rfl⟩

theorem Endpoint.sq_iff (a : Endpoint r F g) (p : Profile E k) (hr : 0 < r) :
    Integrable (fun t : E × E => weight k r t.1 t.2 * F t ^ 2) P ↔
    Integrable (fun z => ‖g z‖ ^ 2) (momentLaw E k) := by
  let H := fun t : E × E => weight k r t.1 t.2 * F t ^ 2
  have m : Measurable H := (weight_meas p r).mul (a.measurable.pow_const (2:ℕ))
  have pos (t) : 0 ≤ H t := mul_nonneg (weight_nonneg p hr _ _) (sq_nonneg _)
  have i (z : E) : Integrable (fun x => H (x,x+z)) := by
    let w := r⁻¹ • z
    have ew : r • w = z := smul_inv_smul₀ hr.ne' _
    apply (((Lp.memLp (g w)).integrable_sq).const_mul
      (k ‖w‖ * ‖w‖ ^ 2 / r ^ finrank ℝ E)).congr
    filter_upwards [a.slice w] with x e
    simp only [H,← ew,translated_weight hr,e]
  refine (orbit_iff m pos i).trans (rescale_iff p hr ?_).symm
  intro z
  simp only [orbit,H,translated_weight hr,integral_const_mul,lp_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [a.slice z] with x e
  rw [e]

/-- Whole-space integrability in the original pair of endpoints.
Neither k itself nor its first moment needs to be integrable. -/
theorem full_iff (p : Profile E k) (hr : 0 < r) (U : VectorField E) :
    MemLp (strain U r) 2 (momentLaw E k) ↔ Integrable
      (fun t : E × E => weight k r t.1 t.2 * extension U t.1 t.2 ^ 2) (volume.prod volume) := by
  exact (memLp_two_iff_integrable_sq_norm (strain_meas U r).aestronglyMeasurable).trans
    ((relative hr U).sq_iff p hr).symm

theorem full_integral (p : Profile E k) (hr : 0 < r) (U : VectorField E)
    (adm : MemLp (strain U r) 2 (momentLaw E k)) :
    (∫ t : E × E, weight k r t.1 t.2 * extension U t.1 t.2 ^ 2 ∂volume.prod volume) =
    ∫ z, ‖strain U r z‖ ^ 2 ∂momentLaw E k := by
  refine (orbit_integral ((full_iff p hr U).mp adm)).trans (rescale p hr ?_)
  intro z
  simp only [orbit,translated_weight hr,integral_const_mul,lp_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [strain_value hr U z] with x e
  rw [e]

end

#print axioms full_iff
#print axioms full_integral

end Elastic

end NonLocalLib.Application.N2
