module

public import NonLocalLib.Application.N2ElasticMaterials
public import NonLocalLib.Application.N2Passage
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

/-- Density property along one arbitrary joint horizon and mesh path.
The comparison functions have zero trace and converge in H¹, while the
trial spaces need only be conforming for their respective nonlocal energies. -/
def Joint (Ω : Set E) (W : ℕ → Submodule ℝ (VectorField E)) :=
  ∀ V, localSpace Ω V → ∃ Z : ℕ → LocalField E, (∀ j, localSpace Ω (Z j)) ∧
    (∀ j, values (Z j) ∈ W j) ∧ Tendsto Z atTop (𝓝 V)

def navierForm (Ω : Set E) (K α : E → ℝ) (U V : LocalField E) :=
  ∫ x in Ω, navier (K x) (α x) (fun i j => tensor U i j x) (fun i j => tensor V i j x)

structure LameWeak (Ω : Set E) (K α : E → ℝ) (f : VectorField E)
    (U : LocalField E) : Prop where
  member : localSpace Ω U
  tested : ∀ V, localSpace Ω V → navierForm Ω K α U V = load f (values V)

variable {K α : E → ℝ} {radii : ℕ → ℝ} {W : ℕ → Submodule ℝ (VectorField E)}
    {f : VectorField E} {U V : LocalField E}

theorem navier_action (p : Profile E k) (s : MeasurableSet Ω) (h : Coeff Ω K α)
    (U V : LocalField E) : navierForm Ω K α U V =
      action k (dilatation Ω K α) (material Ω α) (angular (tensor U)) (angular (tensor V)) :=
  navier_integral p s K α h.bulk h.shear h.bulk_bound h.shear_bound (tensor U) (tensor V)

omit [Nontrivial E] in
theorem angular_sub (U V : LocalField E) :
    angular (tensor (U-V)) = angular (tensor U) - angular (tensor V) := by
  funext z
  simp only [angular,tensor,Pi.sub_apply,Prod.snd_sub,smul_sub,Finset.sum_sub_distrib]

/-- The nonlocal Korn bound gives the local displacement estimate by
recovery along the approximating spaces. -/
theorem local_estimate (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (h : Coeff Ω K α)
    (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0))
    (adm : ∀ j, ∀ U ∈ W j, Admits o.measurableSet k (radii j) U)
    (approx : Joint Ω W) :
    ∃ L : ℝ, 0 < L ∧ ∀ V, localSpace Ω V → ∀ i,
      ‖values V i‖ ^ 2 ≤ L * navierForm Ω K α V V := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  obtain ⟨c,cp,co⟩ := action_lower p o.measurableSet h
  obtain ⟨R,rp,piv⟩ := pivot_control o bounded p mono
  refine ⟨R/c,by positivity,?_⟩
  intro V hv i
  obtain ⟨Z,hz,mem,lz⟩ := approx V hv
  have D := (magnitude_cont.tendsto (tensor V)).comp ((tensor_cont.tendsto V).comp lz)
  obtain ⟨C,b⟩ := uniform_of_eventual (D.eventually
    (ge_mem_nhds (lt_add_one (magnitude (tensor V)))))
  have a j := adm j _ (mem j)
  have bd (j : ℕ) : (∫ z, ‖strain (values (Z j)) (radii j) z‖ ^ 2 ∂momentLaw E k) ≤
      ∫ _ : E, C ^ 2 ∂momentLaw E k :=
    integral_mono ((a j).full p).1 (integrable_const _) fun z =>
      pow_le_pow_left₀ (norm_nonneg _) ((strain_bound (hz j) (hr j) z).trans (b j)) _
  have l : Tendsto (fun j => values (Z j)) atTop (𝓝 (values V)) :=
    (values_cont.tendsto V).comp lz
  have t := action_limit p (dilatation Ω K α) (material Ω α) hv l hr shrinks
    (fun j => (a j).mem p) bd hv hz lz
  rw [navier_action p o.measurableSet h]
  apply le_of_tendsto_of_tendsto' (((tendsto_pi_nhds.mp l) i).norm.pow 2) (t.const_mul (R/c))
  intro j
  refine (piv _ (hr j) _ (a j) i).trans ?_
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ cp).mpr (by
    rw [mul_assoc,mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (co _ _ (a j)) rp.le)

theorem LameWeak.unique (hu : LameWeak Ω K α f U) (hv : LameWeak Ω K α f V)
    (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω) (p : Profile E k)
    (mono : AntitoneOn k (Ioc 0 1)) (h : Coeff Ω K α)
    (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0))
    (adm : ∀ j, ∀ U ∈ W j, Admits o.measurableSet k (radii j) U)
    (approx : Joint Ω W) : U = V := by
  have hd : localSpace Ω (U-V) := fun i => dirichlet_sub (hu.member i) (hv.member i)
  have z : navierForm Ω K α (U-V) (U-V) = 0 := by
    have e := (hu.tested _ hd).trans (hv.tested _ hd).symm
    rw [navier_action p o.measurableSet h,navier_action p o.measurableSet h,angular_sub] at e
    rw [navier_action p o.measurableSet h,angular_sub,action_sub_left p _ _
      (angular_mem p _) ((angular_mem p _).sub (angular_mem p _)) (angular_mem p _),e,sub_self]
  obtain ⟨L,_,b⟩ := local_estimate o bounded p mono h hr shrinks adm approx
  funext i
  apply jet_unique o bounded (hu.member i) (hv.member i)
  have q := b _ hd i
  rw [z,mul_zero] at q
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (q.antisymm (sq_nonneg _))))

end Elastic

end NonLocalLib.Application.N2
