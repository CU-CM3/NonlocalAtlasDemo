module

public import NonLocalLib.Application.N2ElasticJoint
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

/-- Strong convergence of the displacements by a compactness argument
using the full-neighborhood nonlocal test operator. Existence of a local
solution follows by taking the limit of the actual Galerkin solutions. -/
theorem joint_limit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (trace : TraceOn Ω ⊤) (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    {K α : E → ℝ} (h : Coeff Ω K α)
    (radii : ℕ → ℝ) (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0))
    (W : ℕ → Submodule ℝ (VectorField E)) [∀ j, FiniteDimensional ℝ (W j)]
    (adm : ∀ j, ∀ U ∈ W j, Admits o.measurableSet k (radii j) U)
    (approx : Joint Ω W) (f : VectorField E) :
    let discrete := fun j => Galerkin k (dilatation Ω K α) (material Ω α) (W j) f (radii j)
    ∃ (u : ℕ → VectorField E) (U : LocalField E),
      (∀ j, discrete j (u j)) ∧ (∀ j v, discrete j v → v = u j) ∧
      LameWeak Ω K α f U ∧ (∀ V, LameWeak Ω K α f V → V = U) ∧
      Tendsto u atTop (𝓝 (values U)) := by
  intro discrete
  obtain ⟨c,cp,co⟩ := action_lower p o.measurableSet h
  obtain ⟨R,rp,piv⟩ := pivot_control o bounded p mono
  have all (j) : ∃! U, discrete j U := solve o bounded p mono (hr j) (W j) (adm j) cp
    (fun U hu => co _ _ (adm j U hu)) f
  choose u hu using fun j => (all j).exists
  have a j := adm j _ (hu j).member
  let M := ((∑ i, ‖f i‖) * Real.sqrt R / c) ^ 2
  have b (j) : cost o.measurableSet k (radii j) (u j) ≤ M :=
    Galerkin.cost_bound (piv _ (hr j) _ (a j)) rp cp (co _ _ (a j)) (hu j)
  have bd (j) : (∫ z, ‖strain (u j) (radii j) z‖ ^ 2 ∂momentLaw E k) ≤ 2 * M :=
    ((a j).full p).2.trans (mul_le_mul_of_nonneg_left (b j) (by norm_num))
  obtain ⟨comp,cluster⟩ := vector_compact o bounded p mono hr shrinks a b
  have pre : CompactAlong u {g | Supported Ω g ∧ ∀ i, FirstOrder univ (g i)} := along comp cluster
  have post : CompactAlong u {g | ∃ U, LameWeak Ω K α f U ∧ values U = g} := by
    intro ψ hψ
    obtain ⟨φ,g,hφ,⟨off,first⟩,lg⟩ := pre ψ hψ
    let χ := ψ ∘ φ
    have hχ : Tendsto χ atTop atTop := hψ.comp hφ
    choose U hU e using fun i => trace (g i) (Submodule.mem_top) (first i) (off i)
    have equal : values U = g := funext e
    have loc : localSpace Ω U := hU
    have l : Tendsto (fun j => u (χ j)) atTop (𝓝 (values U)) := by rw [equal]; exact lg
    refine ⟨φ,g,hφ,⟨U,⟨loc,?_⟩,equal⟩,lg⟩
    intro V hv
    obtain ⟨Z,hz,mem,lz⟩ := approx V hv
    have test := action_limit p (dilatation Ω K α) (material Ω α) loc l
      (radii:=radii ∘ χ) (fun j => hr (χ j)) (shrinks.comp hχ)
      (fun j => (a (χ j)).mem p) (fun j => bd (χ j)) hv (Z:=Z ∘ χ)
      (fun j => hz (χ j)) (lz.comp hχ)
    have rhs := ((load_cont f).tendsto _).comp ((values_cont.tendsto V).comp (lz.comp hχ))
    rw [navier_action p o.measurableSet h]
    exact tendsto_nhds_unique (test.congr fun j => (hu (χ j)).tested _ (mem (χ j))) rhs
  obtain ⟨_,_,_,⟨U,hU,_⟩,_⟩ := post id tendsto_id
  have one (V : LocalField E) (hv : LameWeak Ω K α f V) : V = U :=
    hv.unique hU o bounded p mono h hr shrinks adm approx
  refine ⟨u,U,hu,fun j _ hv => (all j).unique hv (hu j),hU,one,?_⟩
  exact post.tendsto_of_unique (values U) (fun g => ∃ V, LameWeak Ω K α f V ∧ values V = g)
    (fun _ _ _ hq _ => hq) (by
      rintro g _ ⟨V,hV,rfl⟩
      rw [one V hV])

#print axioms joint_limit

end Elastic

end NonLocalLib.Application.N2
