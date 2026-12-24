module

public import NonLocalLib.Kernel.NeumannLimit
public import NonLocalLib.Kernel.BondInverse
import Mathlib.Tactic.Positivity

/-!
# Inverting the interval form with its mean constraint

Compatible L² elements are represented by ambient classes vanishing
off the interval and having zero integral there. Every restricted L²
load has a zero extension, unique as an ambient class. The graph solver
therefore also solves the physical problem for arbitrary representatives.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace NonLocalLib.Kernel.Neumann

open BondScale BondGraph Isotropic

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)

def compatible : Submodule ℝ X := constraints J True measure_Ioo_lt_top.ne

variable {k f u v : ℝ → ℝ} {h C : ℝ}

theorem trial_iff : Trial k h u ↔ Admissible J J True k h u :=
  ⟨fun a => ⟨a.square, a.outside, fun _ => a.zero, a.finite⟩,
    fun a => ⟨a.square, a.outside, a.zero trivial, a.finite⟩⟩

theorem solution_iff : Solution k h f u ↔ Weak J J True k h f u :=
  ⟨fun a => ⟨trial_iff.mp a.toTrial, fun _ hv => a.weak _ (trial_iff.mpr hv)⟩,
    fun a => ⟨trial_iff.mpr a.toAdmissible, fun _ hv => a.equation _ (trial_iff.mp hv)⟩⟩

theorem controls_graph (pc : Controls k h C) : Poincare J J True k h C := by
  intro g a
  rw [mass_on measurableSet_Ioo a.outside]
  exact pc _ (trial_iff.mpr a)

theorem inverse_bound (p : Profile ℝ k) (hh : 0 < h) (pos : 0 ≤ C) (pc : Controls k h C) :
    ∃ A : X →L[ℝ] X, ‖A‖ ≤ C ∧ Solver J J True k h A :=
  inverse measurableSet_Ioo measurableSet_Ioo measure_Ioo_lt_top.ne p hh pos (controls_graph pc)

theorem compatible_of_solution (a : Solution k h f u) {g : X} (eq : ⇑g =ᵐ[volume] u) :
    g ∈ compatible := by
  constructor
  · filter_upwards [eq] with x hx
    intro out
    exact hx.trans (a.outside x out)
  · intro _
    rw [integral_congr_ae (eq.filter_mono (ae_mono Measure.restrict_le_self)), a.zero]

theorem compatible_inverse (p : Profile ℝ k) (hh : 0 < h) (pos : 0 ≤ C) (pc : Controls k h C) :
    ∃ A : compatible →L[ℝ] compatible, ‖A‖ ≤ C ∧
      ∀ f : compatible, (∃ u, Solution k h f.val u ∧ ⇑(A f).val =ᵐ[volume] u) ∧
        ∀ u, Solution k h f.val u → ⇑(A f).val =ᵐ[volume] u := by
  obtain ⟨B, bound, solve⟩ := inverse_bound p hh pos pc
  have inside (f : compatible) : B f.val ∈ compatible := by
    obtain ⟨u, a, eq⟩ := (solve f.val).1
    exact compatible_of_solution (solution_iff.mpr a) eq
  let A := (B.comp compatible.subtypeL).codRestrict compatible inside
  refine ⟨A, A.opNorm_le_bound pos ?_, fun f => ?_⟩
  · intro f
    exact (B.le_opNorm f.val).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  · obtain ⟨⟨u, a, eq⟩, unique⟩ := solve f.val
    exact ⟨⟨u, solution_iff.mpr a, eq⟩, fun v hv => unique v (solution_iff.mp hv)⟩

theorem Solution.congr_load (a : Solution k h f u) {g : ℝ → ℝ} (eq : f =ᵐ[μ] g) :
    Solution k h g u := by
  refine ⟨a.toTrial, fun v hv => ?_⟩
  rw [a.weak v hv]
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  rw [hx]

theorem unique_solution (p : Profile ℝ k) (hh : 0 < h) (pos : 0 ≤ C)
    (pc : Controls k h C) (i : MemLp f 2 μ) :
    ∃ u, Solution k h f u ∧ ∀ v, Solution k h f v → v =ᵐ[volume] u := by
  obtain ⟨A, _, solve⟩ := inverse_bound p hh pos pc
  have ext : MemLp ((J).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr i
  let g := ext.toLp _
  have eq : ⇑g =ᵐ[μ] f := by
    filter_upwards [ext.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with x hx hi
    exact hx.trans (indicator_of_mem hi _)
  obtain ⟨⟨u, a, e⟩, unique⟩ := solve g
  refine ⟨u, (solution_iff.mpr a).congr_load eq, fun v b => ?_⟩
  exact (unique v (solution_iff.mp (b.congr_load eq.symm))).symm.trans e

theorem Solution.dual_norm (a : Solution k h f u) (p : Profile ℝ k) (hh : 0 < h) :
    IsLeast {B : ℝ | 0 ≤ B ∧ ∀ v, Trial k h v →
      |∫ x in J, f x * v x| ≤ B * Real.sqrt (form J J v k h)}
      (Real.sqrt (form J J u k h)) := by
  have e := (solution_iff.mp a).dual_norm measurableSet_Ioo p hh
  simpa only [trial_iff, BondGraph.seminorm] using e

/-- At a fixed positive horizon the inner ball used in the subdivision
argument can be reduced, so no upper bound on the horizon is necessary. -/
theorem fixed_control (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1)) (hh : 0 < h) :
    ∃ C, 0 < C ∧ Controls k h C := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  let r := min a (1 / h)
  have hr : 0 < r := lt_min core.radius (div_pos zero_lt_one hh)
  have ra : r ≤ a := min_le_left _ _
  have inner : Core k r c :=
    ⟨hr, ra.trans core.unit, core.lower, core.nonneg,
      fun t ht => core.positive t ⟨ht.1, ht.2.trans ra⟩⟩
  have small : r * h ≤ 1 := (le_div_iff₀ hh).mp (min_le_right _ _)
  have hc := core.lower
  refine ⟨(2 * 1 / r) ^ (Module.finrank ℝ ℝ + 2) / c / 1, by positivity, ?_⟩
  intro v a
  rw [← mass_on measurableSet_Ioo a.outside,
    ← energy_eq_form measurableSet_Ioo a.square inner p.measurable hh a.finite]
  exact poincare inner hh small a.square measurableSet_Ioo (convex_Ioo _ _) a.finite zero_lt_one
    (mean_observation a.square a.outside a.zero)

theorem corrected_congr {g : ℝ → ℝ} (eq : f =ᵐ[μ] g) (k : ℝ → ℝ) (h : ℝ) :
    ReflectedLoad.corrected k h f =ᵐ[μ] ReflectedLoad.corrected k h g := by
  filter_upwards [eq] with x hx
  unfold ReflectedLoad.corrected
  rw [hx]
  congr 2
  apply integral_congr_ae
  filter_upwards [eq] with y hy
  rw [hy]

/-- A measurable choice of representative is immaterial to the
single-integral correction, its mean, and its strong L² limit. -/
theorem corrected_sequence {δ : ℕ → ℝ} (p : Profile ℝ k) (i : MemLp f 2 μ)
    (zero : (∫ x in J, f x) = 0) (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0)) :
    ∃ j : ∀ n, MemLp (ReflectedLoad.corrected k (δ n) f) 2 μ,
      (∀ n, (∫ x in J, ReflectedLoad.corrected k (δ n) f x) = 0) ∧
      Tendsto (fun n => (j n).toLp _) atTop (𝓝 (i.toLp f)) := by
  let g := i.toLp f
  have ig := Lp.memLp g
  have mg := (Lp.stronglyMeasurable g).measurable
  have eq : ⇑g =ᵐ[μ] f := i.coeFn_toLp
  have r (n : ℕ) := ReflectedLoad.mem p (pos n) mg ig
  have same (n : ℕ) := corrected_congr eq k (δ n)
  have j (n : ℕ) := (r n).ae_eq (same n)
  refine ⟨j, fun n => ?_, ?_⟩
  · rw [integral_congr_ae (same n).symm, ReflectedLoad.preserves p (pos n) mg ig,
      integral_congr_ae eq, zero]
  · have a := ReflectedLoad.strong p mg ig pos lim
    rw [MemLp.toLp_congr ig i eq] at a
    apply a.congr'
    exact Eventually.of_forall fun n => MemLp.toLp_congr (r n) (j n) (same n)

end NonLocalLib.Kernel.Neumann
