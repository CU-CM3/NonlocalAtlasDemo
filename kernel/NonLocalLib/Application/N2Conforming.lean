module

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

open BondGraph

/-- Intersection with a common L² trial space D before enforcing finite
horizon energy, following the fixed-mesh convention before (3.9). -/
def trialSpace (μ : volume Ω ≠ ⊤) (k : ℝ → ℝ) (δ : ℝ) (D : Submodule ℝ X) :
    Submodule ℝ (space univ Ω False μ k δ) :=
  D.comap (observe _).toLinearMap

/-- The finite-energy and H¹₀ intersections of the same D. For now,
TraceOn is a hypothesis, discharged geometrically in the domain theorem. -/
theorem fixed_physical_limit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (r : ℕ → ℝ) (h : ∀ n, r n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 0))
    (D : Submodule ℝ X) (closed : IsClosed (D : Set X))
    (trace : TraceOn Ω D) (f : X) :
    let W := fun n => trialSpace bounded.measure_lt_top.ne k (r n) D
    ∃ (u : ℕ → E → ℝ) (hu : ∀ n, Discrete (W n) f (u n)) (U : Jet E),
      (∀ n v, Discrete (W n) f v → u n =ᵐ[volume] v) ∧
      LocalDiscrete Ω D f U ∧ (∀ V, LocalDiscrete Ω D f V → V = U) ∧
      Tendsto (fun n => (hu n).square.asLp) atTop (𝓝 U.1) := by
  intro W
  let μ : volume Ω ≠ ⊤ := bounded.measure_lt_top.ne
  let full := fun n => space univ Ω False μ k (r n)
  let : ∀ n, CompleteSpace (full n) := fun n =>
    (space_closed univ o.measurableSet False μ k (r n)).completeSpace_coe
  let : ∀ n, CompleteSpace (W n) := fun n =>
    (closed.preimage (observe (full n)).continuous).completeSpace_coe
  refine physical_limit o bounded p mono r h lim W D closed (fun n x => x.property) ?_ trace f
  intro V hV inD
  refine ⟨fun _ => V, fun _ => hV, ?_, tendsto_const_nhds⟩
  intro n
  obtain ⟨x, hx, _⟩ := lift_dirichlet μ o bounded p mono (h n).1 hV
  exact ⟨⟨x, show observe _ x ∈ D by rw [hx]; exact inD⟩, hx⟩

/-- Projection of a local trial space onto its L² coordinate. -/
def state (D : Submodule ℝ (Jet E)) : D →ₗ[ℝ] X :=
  (LinearMap.fst ℝ _ _).comp D.subtype

omit [Nontrivial E] in
theorem state_injective (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    {D : Submodule ℝ (Jet E)} (inside : (D : Set (Jet E)) ⊆ dirichlet Ω) :
    Function.Injective (state D) := fun a b e =>
  Subtype.ext (jet_unique o bounded (inside a.property) (inside b.property) e)

-- claim: N2-theorem-3-11@1
/-- N2 Theorem 3.11, p. 1654. For any fixed finite-dimensional subspace
of H¹₀, construct both Galerkin solutions from the physical equations.
Along every shrinking horizon path their difference tends to zero in
the local energy norm. The fixed-space isomorphism follows from the
closed smooth graph and finite dimensionality. -/
theorem conformingLimit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (r : ℕ → ℝ) (h : ∀ n, r n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 0))
    (D : Submodule ℝ (Jet E)) [FiniteDimensional ℝ D]
    (inside : (D : Set (Jet E)) ⊆ dirichlet Ω) (f : X) :
    let S := LinearMap.range (state D)
    let W := fun n => trialSpace bounded.measure_lt_top.ne k (r n) S
    ∃ (u : ℕ → E → ℝ) (hu : ∀ n, Discrete (W n) f (u n)) (U : Jet E) (q : ℕ → Jet E),
      (∀ n v, Discrete (W n) f v → u n =ᵐ[volume] v) ∧
      LocalDiscrete Ω S f U ∧ (∀ V, LocalDiscrete Ω S f V → V = U) ∧ U ∈ D ∧
      (∀ n, q n ∈ D ∧ (q n).1 = (hu n).square.asLp) ∧
      Tendsto (fun n => Real.sqrt (localEnergy (q n - U) (q n - U))) atTop (𝓝 0) := by
  intro S W
  have trace : TraceOn Ω S := by
    rintro g ⟨y, hy⟩ _ _
    exact ⟨y.val, inside y.property, hy⟩
  obtain ⟨u, hu, U, unique, hU, one, l⟩ :=
    fixed_physical_limit o bounded p mono r h lim S S.isClosed_of_finiteDimensional trace f
  have mem (n) : (hu n).square.asLp ∈ S := by
    obtain ⟨x, ex⟩ := (hu n).member
    rw [← lp_eq (hu n).square ex]
    exact x.property
  let x : ℕ → S := fun n => ⟨_, mem n⟩
  let y : S := ⟨_, hU.member⟩
  let e : D ≃ₗ[ℝ] S := LinearEquiv.ofInjective (state D) (state_injective o bounded inside)
  have eq (z : S) : (e.symm z).val.1 = z.val :=
    congrArg Subtype.val (e.apply_symm_apply z)
  have lt : Tendsto x atTop (𝓝 y) := tendsto_subtype_rng.mpr l
  have li := e.symm.toLinearMap.continuous_of_finiteDimensional
  have ly : (e.symm y).val = U :=
    jet_unique o bounded (inside (e.symm y).property) hU.energy (eq y)
  let q := fun n => (e.symm (x n)).val
  have lq : Tendsto q atTop (𝓝 U) := by
    rw [← ly]
    exact tendsto_subtype_rng.mp ((li.tendsto y).comp lt)
  refine ⟨u, hu, U, q, unique, hU, one, ly ▸ (e.symm y).property,
    fun n => ⟨(e.symm (x n)).property, eq (x n)⟩, ?_⟩
  have lim0 := (energy_cont (lq.sub_const U) (lq.sub_const U)).sqrt
  simpa [localEnergy] using lim0

#print axioms conformingLimit

end NonLocalLib.Application.N2
