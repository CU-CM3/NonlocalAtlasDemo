module

public import NonLocalLib.Application.N2ElasticKorn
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

open BondGraph

omit [Nontrivial E] in
theorem cost_nonneg (s : MeasurableSet Ω) (k : ℝ → ℝ) (r : ℝ) (U : VectorField E) :
    0 ≤ cost s k r U := integral_nonneg fun _ => sq_nonneg _

theorem pivot_control (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ U : VectorField E,
      Admits o.measurableSet k r U → ∀ i : I, ‖U i‖ ^ 2 ≤ C * cost o.measurableSet k r U := by
  obtain ⟨a, C, ha, unit, pos, bd⟩ := korn (s := o.measurableSet) p mono
  obtain ⟨R, L, large, lp, lower⟩ := exterior_observation bounded
  have rp : 0 < R := zero_lt_one.trans_le large
  let A := (2 * R / (a/2)) ^ (finrank ℝ E + 2) / 1 / L
  have ap : 0 < A := by unfold A; positivity
  refine ⟨A*C, by positivity, fun r hr U h i => ?_⟩
  obtain ⟨sq, eq⟩ := representative o.measurableSet (h.off i)
  have same := (lp_eq sq eq).symm
  have off (x : E) (hx : x ∉ Ω) : Ω.indicator ⇑(U i) x = 0 := indicator_of_notMem hx _
  obtain ⟨f,b⟩ := bd _ hr.1 U h i _ sq same
  have core := flat_core ha unit
  have size := (mul_le_of_le_one_right core.radius.le hr.2).trans (core.unit.trans large)
  rw [← same, Square.norm_sq, mul_assoc]
  exact (poincare core hr.1 size sq MeasurableSet.univ convex_univ f lp
    (lower _ sq off)).trans (mul_le_mul_of_nonneg_left b ap.le)

variable {radii : ℕ → ℝ} {W : ℕ → VectorField E}

theorem component_compact (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (hr : ∀ n, radii n ∈ Ioc (0:ℝ) 1) (lim : Tendsto radii atTop (𝓝 0))
    (adm : ∀ n, Admits o.measurableSet k (radii n) (W n))
    {M : ℝ} (bd : ∀ n, cost o.measurableSet k (radii n) (W n) ≤ M) (i : I) :
    IsCompact (closure (range (fun n => W n i))) ∧
      ∀ g, MapClusterPt g atTop (fun n => W n i) →
        FirstOrder univ g ∧ ∀ᵐ x ∂volume, x ∉ Ω → g x = 0 := by
  obtain ⟨a, C, ha, unit, pos, est⟩ := korn (s := o.measurableSet) p mono
  obtain ⟨D, dp, control⟩ := pivot_control o bounded p mono
  let u := fun n => Ω.indicator ⇑(W n i)
  have sq (n) : Square (u n) := (representative o.measurableSet ((adm n).off i)).1
  have eq (n) : (sq n).asLp = W n i :=
    (lp_eq (sq n) (representative o.measurableSet ((adm n).off i)).2).symm
  have f (n) := est _ (hr n).1 _ (adm n) i _ (sq n) (eq n)
  have b (n) : mass (u n) ≤ D * M := by
    rw [← (sq n).norm_sq, eq]
    exact (control _ (hr n) _ (adm n) i).trans
      (mul_le_mul_of_nonneg_left (bd n) dp.le)
  have e (n) : energy univ (u n) (flat a) (radii n) ≤ C * M :=
    (f n).2.trans (mul_le_mul_of_nonneg_left (bd n) pos.le)
  have t := compact_first (regular_space o.measurableSet bounded) isOpen_univ convex_univ
    (flat_core ha unit) (fun n => (hr n).1) lim sq (fun _ _ hx => indicator_of_notMem hx _)
    (fun n => (f n).1) (Eventually.of_forall b) e
  simp_rw [eq] at t
  exact t

theorem vector_compact (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (hr : ∀ n, radii n ∈ Ioc (0:ℝ) 1) (lim : Tendsto radii atTop (𝓝 0))
    (adm : ∀ n, Admits o.measurableSet k (radii n) (W n))
    {M : ℝ} (bd : ∀ n, cost o.measurableSet k (radii n) (W n) ≤ M) :
    IsCompact (closure (range W)) ∧ ∀ g, MapClusterPt g atTop W →
      Supported Ω g ∧ ∀ i, FirstOrder univ (g i) := by
  have co := component_compact o bounded p mono hr lim adm bd
  constructor
  · let S := fun i => closure (range (fun n => W n i))
    have cmp : IsCompact (Set.pi univ S) := isCompact_univ_pi fun i => (co i).1
    apply cmp.of_isClosed_subset isClosed_closure
    apply closure_minimal _ cmp.isClosed
    rintro _ ⟨n,rfl⟩ i _
    exact subset_closure (mem_range_self n)
  · intro g hg
    obtain ⟨ψ,hψ,l⟩ := hg.tendsto_subseq
    have each i := (co i).2 (g i) (MapClusterPt.of_comp hψ.tendsto_atTop
      (tendsto_pi_nhds.mp l i).mapClusterPt)
    exact ⟨fun i => (each i).2, fun i => (each i).1⟩

#print axioms vector_compact

end Elastic

end NonLocalLib.Application.N2
