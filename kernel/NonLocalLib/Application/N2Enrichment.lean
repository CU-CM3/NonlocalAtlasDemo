module

public import NonLocalLib.Application.N2Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

open NonLocalLib.Application.C10.Average
open NonLocalLib.Application.C10 (Space)
variable {n : ℕ}
local notation "R" => Space n
local notation "Y" => Lp ℝ 2 (volume : Measure (Space n))

variable {Ω K : Set (Space n)} {u : Space n → ℝ}
    {d : Fin (finrank ℝ (Space n)) → Space n → ℝ}

/-- A δ-independent approximation property at the local endpoint, as
in (3.9). It is enough to have this property for a subspace such as
continuous boundary-zero P1, along every refining sequence of meshes. -/
def LocalDensity (Ω : Set R) (V : ℝ → Submodule ℝ (Jet R)) : Prop :=
  ∀ h : ℕ → ℝ, (∀ j, 0 < h j) → Tendsto h atTop (𝓝 0) →
    ∀ U ∈ dirichlet Ω, ∃ z : ℕ → Jet R, (∀ j, z j ∈ V (h j)) ∧
      Tendsto (fun j => Real.sqrt (localEnergy (z j - U) (z j - U))) atTop (𝓝 0)

open BondGraph

variable [NeZero n] {k : ℝ → ℝ}

theorem local_energy_limit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile R k) (mono : AntitoneOn k (Ioc 0 1)) {U : Jet R}
    (hu : U ∈ dirichlet Ω) {z : ℕ → Jet R} (hz : ∀ j, z j ∈ dirichlet Ω)
    (lim : Tendsto (fun j => Real.sqrt (localEnergy (z j - U) (z j - U))) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 U) := by
  obtain ⟨C, pos, est⟩ := dirichlet_poincare o bounded p mono
  suffices t : Tendsto (fun j => (z j).1) atTop (𝓝 U.1) ∧
      Tendsto (fun j => (z j).2) atTop (𝓝 U.2) from t.1.prodMk_nhds t.2
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have t := lim.const_mul (Real.sqrt C)
    rw [mul_zero] at t
    apply squeeze_zero (fun j => norm_nonneg _) _ t
    intro j
    have r := Real.sqrt_le_sqrt (est _ (dirichlet_sub (hz j) hu))
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul pos.le] at r
    exact r
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun j => norm_nonneg _) _ lim
    intro j
    rw [local_diag]
    have b := Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun l => ‖(z j - U).2 l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i))
    rw [Real.sqrt_sq (norm_nonneg _)] at b
    exact b

-- claim: N2-theorem-3-8@2
/-- N2 Theorem 3.8, p. 1652. Given a common local comparison subspace
with (3.9) at δ = 0, any conforming enrichment in the physical nonlocal
space converges. No restriction on δ/h, no joint-energy approximation
assumption, and no trace assumption beyond the local graph geometry. -/
theorem enrichedLimit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (geo : GraphBoundary Ω) (p : Profile R k) (mono : AntitoneOn k (Ioc 0 1))
    (r : ℕ → ℝ) (hr : ∀ j, r j ∈ Ioc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 0))
    (h : ℕ → ℝ) (hp : ∀ j, 0 < h j) (mesh : Tendsto h atTop (𝓝 0))
    (V : ℝ → Submodule ℝ (Jet R)) (dense : LocalDensity Ω V)
    (inside : ∀ j, (V (h j) : Set (Jet R)) ⊆ dirichlet Ω)
    (W : ∀ j, Submodule ℝ (space univ Ω False bounded.measure_lt_top.ne k (r j)))
    [∀ j, CompleteSpace (W j)]
    (contains : ∀ j, trialSpace bounded.measure_lt_top.ne k (r j)
      (LinearMap.range (state (V (h j)))) ≤ W j) (f : Y) :
    ∃ (u : ℕ → R → ℝ) (hu : ∀ j, Discrete (W j) f (u j)) (U : Jet R),
      (∀ j v, Discrete (W j) f v → u j =ᵐ[volume] v) ∧
      LocalDiscrete Ω ⊤ f U ∧ (∀ Z, LocalDiscrete Ω ⊤ f Z → Z = U) ∧
      Tendsto (fun j => (hu j).square.asLp) atTop (𝓝 U.1) := by
  refine physical_limit o bounded p mono r hr lim W ⊤ isClosed_univ
    (fun _ _ => Submodule.mem_top) ?_ (trace_of_segments o bounded geo.segments ⊤) f
  intro U hu _
  obtain ⟨z, hz, approx⟩ := dense h hp mesh U hu
  have admissible (j) := inside j (hz j)
  refine ⟨z, admissible, ?_, local_energy_limit o bounded p mono hu admissible approx⟩
  intro j
  obtain ⟨x, eq, _⟩ :=
    lift_dirichlet bounded.measure_lt_top.ne o bounded p mono (hr j).1 (admissible j)
  refine ⟨⟨x, contains j ?_⟩, eq⟩
  exact ⟨⟨_, hz j⟩, eq.symm⟩

#print axioms enrichedLimit

end NonLocalLib.Application.N2
