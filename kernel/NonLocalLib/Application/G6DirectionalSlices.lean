module

public import NonLocalLib.Application.G6CloudBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, slicing the energy and retaining the boundary weights
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
variable {c : ℝ}
open scoped RealInnerProductSpace ContDiff
variable {z : E} {d f : E → ℝ}

def lens (D : Set E) (ρ : E → ℝ) (k x : E) :=
  D.indicator ρ x * D.indicator ρ (x+k)

def quotient (D : Set E) (u : E → ℝ) (r : ℝ) (z x : E) :=
  increment D u (r • z) x / r

def slice (D : Set E) (ρ : E → ℝ) (u : E → ℝ) (r : ℝ) (z : E) :=
  ∫ x, lens D ρ (r • z) x * quotient D u r z x ^ 2

def directed (D : Set E) (ρ : E → ℝ) (g : E → E) (z : E) :=
  ∫ x, (D.indicator ρ x)^2 * ⟪z,g x⟫^2

def bulk (D : Set E) (ρ : E → ℝ) (g : E → E) :=
  ∫ x, (D.indicator ρ x)^2 * ‖g x‖^2

omit [IsProbabilityMeasure μ] in
theorem Region.lens_meas (h : Region D μ ρ a b) (k : E) : Measurable (lens D ρ k) :=
  h.cut.mul (h.cut.comp (measurable_id.add measurable_const))

omit [IsProbabilityMeasure μ] in
theorem Region.lens_bounds (h : Region D μ ρ a b) (k x : E) :
    0 ≤ lens D ρ k x ∧ lens D ρ k x ≤ b^2 := by
  rw [sq]
  exact ⟨mul_nonneg (h.density_nn _) (h.density_nn _),
    mul_le_mul (h.upper _) (h.upper _) (h.density_nn _) h.pos.le⟩

omit [IsProbabilityMeasure μ] in
theorem Region.lens_limit (h : Region D μ ρ a b) (x : E) :
    Tendsto (fun k => lens D ρ k x) (𝓝 0) (𝓝 ((D.indicator ρ x)^2)) := by
  unfold lens
  by_cases hx : x ∈ D
  · have ht : Tendsto (fun k : E => x+k) (𝓝 0) (𝓝 x) :=
      by
        have hh : Continuous (fun k : E => x+k) := continuous_const.add continuous_id
        simpa only [add_zero] using hh.tendsto 0
    simp only [indicator_of_mem hx,sq]
    refine (((h.continuous.continuousAt (h.domain.mem_nhds hx)).tendsto.comp ht).const_mul
      (ρ x)).congr' ?_
    filter_upwards [ht.eventually (h.domain.mem_nhds hx)] with k hk
    simp [indicator_of_mem hk]
  simp [hx]

omit [IsProbabilityMeasure μ] in
theorem Region.lens_int (h : Region D μ ρ a b) (hf : Integrable f volume) (k : E) :
    Integrable (fun x => lens D ρ k x * f x) volume := by
  refine (hf.norm.const_mul (b^2)).mono'
    ((h.lens_meas k).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (h.lens_bounds k x).1]
  exact mul_le_mul_of_nonneg_right (h.lens_bounds k x).2 (norm_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem Region.rho_int (h : Region D μ ρ a b) (hf : Integrable f volume) :
    Integrable (fun x => (D.indicator ρ x)^2 * f x) volume := by
  simpa only [lens,add_zero,sq] using h.lens_int hf 0

theorem quotient_mem (hu : Square u) (hd : MeasurableSet D) (r : ℝ) (z : E) :
    MemLp (quotient D u r z) 2 volume := by
  have hm : Measurable (increment D u (r • z)) :=
    (hu.meas hd).comp (measurable_const.prodMk measurable_id)
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (hu.integrable hd (r • z))
  unfold quotient
  simp only [div_eq_mul_inv]
  exact hi.mul_const r⁻¹

omit [IsProbabilityMeasure μ] in
theorem Region.slice_nn (h : Region D μ ρ a b) (u : E → ℝ) (r : ℝ) (z : E) :
    0 ≤ slice D ρ u r z := integral_nonneg fun _ =>
  mul_nonneg (h.lens_bounds _ _).1 (sq_nonneg _)

#print axioms Region.lens_meas
#print axioms Region.lens_bounds
#print axioms Region.lens_limit
#print axioms Region.lens_int
#print axioms Region.rho_int
#print axioms quotient_mem
#print axioms Region.slice_nn

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
variable {c : ℝ}
open scoped RealInnerProductSpace ContDiff
variable {z : E} {d f : E → ℝ}

theorem raw_to_slice (hr : 0 < r) (z : E) :
    (∫ x, raw D ρ η u r (r • z,x)) / r^2 =
      η ‖z‖ * slice D ρ u r z := by
  rw [slice,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  simp only [raw,norm_smul,Real.norm_of_nonneg hr.le,mul_div_cancel_left₀ _ hr.ne',
    quotient,increment,lens]
  by_cases hx : x ∈ D
  · by_cases hy : x + r • z ∈ D
    · rw [ite_eq_left ⟨hx,hy⟩]; ring
    simp [hy]
  simp [hx]

theorem Region.slices (h : Region D μ ρ a b) (hp : Profile η)
    (hr : 0 < r) (hu : MemLp u 2 μ) :
    Integrable (fun z => η ‖z‖ * slice D ρ u r z) volume ∧
    eng η μ (finrank ℝ E) 2 r u = ∫ z, η ‖z‖ * slice D ρ u r z := by
  obtain ⟨hi,he⟩ := h.raw_formula hp hr hu
  let F := fun k : E => ∫ x, raw D ρ η u r (k,x)
  have hs : (fun z => η ‖z‖ * slice D ρ u r z) = fun z => F (r • z) / r^2 :=
    funext fun z => (raw_to_slice hr z).symm
  rw [hs]
  refine ⟨(hi.integral_prod_left.comp_smul hr.ne').div_const _,?_⟩
  rw [he,integral_prod _ hi,integral_div,Measure.integral_comp_smul_of_nonneg vol F r (hR:=hr.le),
    smul_eq_mul,pow_add]
  change (∫ k, F k) / _ = _
  field_simp

omit [IsProbabilityMeasure μ] in
theorem Region.below_slice (h : Region D μ ρ a b) (hu : Square u) (r : ℝ) (z : E) :
    a^2 * (∫ x, quotient D u r z x ^ 2) ≤ slice D ρ u r z := by
  have hi := (quotient_mem hu h.domain.measurableSet r z).integrable_sq
  rw [← integral_const_mul]
  refine integral_mono (hi.const_mul _) (h.lens_int hi _) (fun x => ?_)
  by_cases hx : x ∈ D ∧ x+r • z ∈ D
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [lens,indicator_of_mem hx.1,indicator_of_mem hx.2,sq]
    exact mul_le_mul (h.limits _ hx.1).1 (h.limits _ hx.2).1 h.lower.le
      (h.lower.le.trans (h.limits _ hx.1).1)
  simp [quotient,increment,hx]

#print axioms raw_to_slice
#print axioms Region.slices
#print axioms Region.below_slice

end NonLocalLib.Application.G6.Physical
