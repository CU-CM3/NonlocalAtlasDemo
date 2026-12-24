module

public import NonLocalLib.Application.N2ElasticCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S12 · Uniform Korn inequality for an arbitrary upper horizon

The full energy counts both orientations of each pair, including
those entering the material domain from the exterior. After extension
by zero the same fields can be used at every horizon. Only bonds
of length at most δ contribute, and the collar has thickness 2δ.
-/

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace Classical
open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.SourceForm
open NonLocalLib.Application.N2.Elastic

namespace NonLocalLib.Application.S12.Static

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ μ lam : ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "I" => Fin (finrank ℝ E)
local notation "d" => (finrank ℝ E : ℝ)
local notation "ν" => momentLaw E k

open BondGraph

theorem strain_add (U V : VectorField E) (δ : ℝ) :
    strain (U+V) δ = strain U δ + strain V δ := by
  ext1 z
  simp only [strain, mixed, project, Pi.add_apply, smul_add, Finset.sum_add_distrib,
    diff, map_add, add_sub_add_comm]

theorem strain_smul (U : VectorField E) (t δ : ℝ) :
    strain (t • U) δ = t • strain U δ := by
  ext1 z
  simp only [strain, mixed, project, Pi.smul_apply, smul_comm _ t, ← Finset.smul_sum,
    diff, map_smul, smul_sub]

/-- The energy space in the coordinates y = x+δz. Each component
belongs to L² in x. The weighted norm in z counts the projected
difference along the bond, not the full vector difference. -/
def domain (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) : Submodule ℝ (VectorField E) where
  carrier := {U | Supported Ω U ∧ MemLp (strain U δ) 2 (momentLaw E k)}
  zero_mem' := by
    constructor
    · intro i
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure E))] with x hx
      intro _
      exact hx
    · have Z : strain (0 : VectorField E) δ = 0 := by ext1 z; simp [strain,mixed,project,diff]
      rw [Z]
      exact MemLp.zero
  add_mem' := by
    intro U V h g
    refine ⟨?_,by rw [strain_add]; exact h.2.add g.2⟩
    intro i
    filter_upwards [h.1 i, g.1 i, Lp.coeFn_add (U i) (V i)] with x hx hy e
    intro a
    rw [Pi.add_apply, e, Pi.add_apply, hx a, hy a, zero_add]
  smul_mem' := by
    intro c U h
    refine ⟨?_,by rw [strain_smul]; exact h.2.const_smul c⟩
    intro i
    filter_upwards [h.1 i, Lp.coeFn_smul c (U i)] with x hx e
    intro a
    rw [Pi.smul_apply, e, Pi.smul_apply, hx a, smul_zero]

def bond (k : ℝ → ℝ) (δ : ℝ) (U V : VectorField E) : ℝ :=
  ∫ z, ⟪strain U δ z, strain V δ z⟫ ∂momentLaw E k

def massSq (U : VectorField E) := ∑ i, ‖U i‖ ^ 2

theorem admitted (s : MeasurableSet Ω) {U : VectorField E} (h : U ∈ domain Ω k δ) :
    Admits s k δ U ∧ cost s k δ U ≤ bond k δ U U := by
  have i := (memLp_two_iff_integrable_sq_norm (strain_meas U δ).aestronglyMeasurable).mp h.2
  have b (z : E) : ‖mask s (strain U δ z)‖ ^ 2 ≤ ‖strain U δ z‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mask_ae s (strain U δ z)] with x hx
    rw [hx]
    by_cases a : x ∈ Ω
    · rw [indicator_of_mem a]
    rw [indicator_of_notMem a,norm_zero]
    exact norm_nonneg _
  have j : Integrable (fun z => ‖mask s (strain U δ z)‖ ^ 2) ν := by
    refine i.mono' (((mask s).continuous.comp_stronglyMeasurable
      (strain_meas U δ)).norm.measurable.pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact b z
  refine ⟨⟨h.1,j⟩,?_⟩
  simp only [bond,real_inner_self_eq_norm_sq]
  exact integral_mono j i b

theorem uniformKorn [Nontrivial E] (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (D : ℝ) (hd : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) D, ∀ U ∈ domain Ω k δ,
      massSq U ≤ C * bond k δ U U := by
  obtain ⟨a, C, ha, unit, pos, bd⟩ := korn (s := o.measurableSet) p mono
  obtain ⟨R, L, large, lp, lower⟩ := exterior_observation bounded
  have rp : 0 < R := zero_lt_one.trans_le large
  let q := min (a/2) (1/D)
  have hq : 0 < q := lt_min (half_pos ha) (by positivity)
  have hq' : q ≤ a/2 := min_le_left ..
  have core : Core (flat a) q 1 :=
    ⟨hq,hq'.trans (flat_core ha unit).unit,one_pos,(flat_core ha unit).nonneg,
      fun x hx => (flat_core ha unit).positive x ⟨hx.1,hx.2.trans hq'⟩⟩
  let A := (2 * R / q) ^ (finrank ℝ E + 2) / 1 / L
  have ap : 0 < A := by unfold A; positivity
  have dp : 0 < d := Nat.cast_pos.mpr (finrank_pos (R := ℝ))
  refine ⟨d * (A*C), by positivity, fun r hr U h => ?_⟩
  obtain ⟨adm,le⟩ := admitted o.measurableSet h
  have size : q * r ≤ R := by
    apply (mul_le_mul_of_nonneg_left hr.2 hq.le).trans
    exact ((le_div_iff₀ hd).mp (min_le_right (a/2) (1/D))).trans large
  have one (i : I) : ‖U i‖ ^ 2 ≤ A*C * bond k r U U := by
    obtain ⟨sq, eq⟩ := representative o.measurableSet (adm.off i)
    have same := (lp_eq sq eq).symm
    have off (x : E) (hx : x ∉ Ω) : Ω.indicator ⇑(U i) x = 0 := indicator_of_notMem hx _
    obtain ⟨f,b⟩ := bd _ hr.1 U adm i _ sq same
    rw [← same, Square.norm_sq, mul_assoc]
    exact (poincare core hr.1 size sq MeasurableSet.univ convex_univ f lp
      (lower _ sq off)).trans (mul_le_mul_of_nonneg_left
        (b.trans (mul_le_mul_of_nonneg_left le pos.le)) ap.le)
  apply (Finset.sum_le_sum fun i _ => one i).trans_eq
  simp [mul_assoc]

#print axioms uniformKorn

end NonLocalLib.Application.S12.Static
