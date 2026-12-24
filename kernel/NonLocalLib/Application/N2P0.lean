module

public import NonLocalLib.Application.N2CellEnergy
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

variable [NeZero n] {k : ℝ → ℝ}

omit [NeZero n] in
/-- For a bounded graph domain, distributional Poisson solutions in
the zero-extended H¹ class solve the full H¹₀ variational equation. -/
theorem poisson_local (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (geo : GraphBoundary Ω) {f g : Y} (h : Poisson Ω f g) :
    ∃ U, LocalDiscrete Ω ⊤ f U ∧ U.1 = g := by
  obtain ⟨U,hU,eq⟩ := trace_of_segments o bounded geo.segments ⊤ g
    Submodule.mem_top h.derivative h.outside
  refine ⟨U, ⟨hU, Submodule.mem_top, ?_⟩, eq⟩
  intro V hV _
  obtain ⟨v, hv, lv⟩ := smooth_density hV
  apply tendsto_nhds_unique (energy_cont (tendsto_const_nhds (x := U)) lv)
  apply ((tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) lv.fst_nhds).congr
  intro j
  rw [← dirichlet_green o bounded hU (hv j), eq, localPair,
    h.tests (v j) (hv j).smooth (hv j).compact (hv j).inside]
  change ⟪f, (hv j).square.asLp⟫ = _
  rw [test_lp, ← integral_indicator o.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
  · have z : v j x = 0 := Classical.byContradiction fun nz =>
      hx ((hv j).inside (subset_tsupport _ nz))
    rw [indicator_of_notMem hx, z, mul_zero]

-- claim: N2-theorem-3-13@2
/-- N2 Theorem 3.13, p. 1656. Full P0 on any uniformly shape-regular
convex partition with diameter at most h suffices, even if the trial
space is larger. The radius and h/r shrink independently. In addition
to the convergence, derive finiteness of the radial first moment from
conformity on a single mesh whenever Ω is nonempty. -/
theorem cellsLimit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (geo : GraphBoundary Ω) (p : Profile R k) (mono : AntitoneOn k (Ioc 0 1))
    (r : ℕ → ℝ) (hr : ∀ j, r j ∈ Ioc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 0))
    (h : ℕ → ℝ) (hp : ∀ j, 0 < h j) (small : Tendsto (fun j => h j / r j) atTop (𝓝 0))
    {L : ℝ} (lp : 0 ≤ L) (M : ∀ j, Cells Ω L (h j))
    (W : ∀ j, Submodule ℝ (BondGraph.space univ Ω False bounded.measure_lt_top.ne k (r j)))
    [∀ j, CompleteSpace (W j)] (full : ∀ j, (M j).Conforming (W j)) (f : Y) :
    (Ω.Nonempty → Integrable (fun z : R => k ‖z‖ * ‖z‖)) ∧
    ∃ (u : ℕ → R → ℝ) (hu : ∀ j, Discrete (W j) f (u j)) (U : Jet R),
      (∀ j v, Discrete (W j) f v → u j =ᵐ[volume] v) ∧
      LocalDiscrete Ω ⊤ f U ∧ (∀ Z, LocalDiscrete Ω ⊤ f Z → Z = U) ∧
      Tendsto (fun j => (hu j).square.asLp) atTop (𝓝 U.1) := by
  refine ⟨fun ne => first_of_p0 o bounded ne p mono (hr 0)
    ((M 0).flag_trial o.measurableSet p (hr 0).1 (full 0)), ?_⟩
  have approx := cell_approximation o bounded p mono hr hp small lp M full
  obtain ⟨u, hu, unique, comp, cluster⟩ :=
    NonLocalLib.Application.N2Volume.volumeGalerkinCompact o bounded p mono r hr lim W f
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, pos, bd⟩ := volumePoincare o bounded p mono
  have est (j) : Estimate Ω k (r j) C := fun v hv =>
    bd _ (hr j) v hv.square hv.outside hv.finite
  have sol := cluster_poisson core o bounded p (fun j => (hr j).1) lim pos.le est approx hu cluster
  have all : CompactAlong (fun j => (hu j).square.asLp)
      {g | ∃ U, LocalDiscrete Ω ⊤ f U ∧ U.1 = g} :=
    along comp fun g hg => poisson_local o bounded geo (sol g hg)
  obtain ⟨_, _, _, ⟨U, hU, _⟩, _⟩ := all id tendsto_id
  have one (V : Jet R) (hV : LocalDiscrete Ω ⊤ f V) : V = U :=
    hV.unique hU o bounded p mono
  refine ⟨u, hu, U, unique, hU, one, ?_⟩
  exact all.tendsto_of_unique U.1 (fun g => ∃ V, LocalDiscrete Ω ⊤ f V ∧ V.1 = g)
    (fun _ _ _ hq _ => hq) (by
      rintro g _ ⟨V, hV, rfl⟩
      rw [one V hV])

#print axioms cellsLimit

end NonLocalLib.Application.N2
