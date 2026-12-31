module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import NonLocalLib.Application.G5EmpiricalMaps
public import NonLocalLib.Application.G6NormalizedLimit
public import NonLocalLib.Kernel.DegreeFloor
public import NonLocalLib.Kernel.DegreeLimit
public import NonLocalLib.Kernel.MatchLipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, volume bounds and radial integrability
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric
variable {d : ℕ}

theorem box_near {x : Grid d} (hx : x ∈ core d) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ u, x ∈ block u s ∧ block u s ⊆ core d := by
  let u : Grid d := fun i => min (x i) (1-s)
  refine ⟨u,mem_block.mpr fun i => ?_,?_⟩
  · refine ⟨min_le_left _ _,?_⟩
    dsimp [u]
    rw [← min_add_add_right,lt_min_iff]
    exact ⟨by linarith,by linarith [(in_core.mp hx i).2]⟩
  intro z hz
  refine in_core.mpr fun i => ?_
  obtain ⟨hl,hu⟩ := mem_block.mp hz i
  exact ⟨lt_of_lt_of_le (lt_min (in_core.mp hx i).1 (by linarith)) hl,
    lt_of_lt_of_le hu (by linarith [show u i ≤ 1-s from min_le_right _ _])⟩

variable {E ι : Type*} [MetricSpace E] [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E}
    {e : ι → Grid d ≃ₜ E} {a b L : ℝ}

/-- A quantitative version of the volume bound on p. 34. Every
point, even in a boundary chart, has a box inside the domain. -/
theorem chart_mass (h : Windows μ D e a b L) {x : E} (hx : x ∈ D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ L) :
    a / (2*L)^d * t^d ≤ μ.real (ball x t) := by
  rw [h.cover] at hx
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
  have hp := h.bound
  let s := t / (2*L)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨u,hu,hsub⟩ := box_near hy hs hs'
  have hball : e i '' block u s ⊆ ball (e i y) t := by
    rintro _ ⟨z,hz,rfl⟩
    apply mem_ball.mpr
    refine (h.speed i _ _).trans_lt ((mul_le_mul_of_nonneg_left
      (block_distance u hs.le z hz y hu) hp.le).trans_lt ?_)
    have he : L * s = t / 2 := by unfold s; field_simp
    rw [he]
    linarith
  have hl := (h.volume_control i _ (measurable_block u s) hsub).1
  rw [volume_block u hs.le] at hl
  refine le_trans (le_of_eq ?_) (hl.trans (measureReal_mono hball))
  unfold s
  rw [div_pow]
  ring

theorem uniform_balls (h : Windows μ D e a b L) : SmallBalls μ d :=
  ⟨a / (2*L)^d,L,by have := h.lower; have := h.bound; positivity,h.bound,
    h.fixed.mono fun _ hx _ ht hr => chart_mass h hx ht hr⟩

#print axioms box_near
#print axioms chart_mass
#print axioms uniform_balls

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Module
variable {η : ℝ → ℝ} {d : ℕ}

/-- Conditions (K1) and (K2) concern nonnegative radii exclusively. -/
def extendProfile (η : ℝ → ℝ) (r : ℝ) := η (max r 0)

theorem from_radii (ha : ∀ r ≥ 0, 0 ≤ η r) (hm : AntitoneOn η (Ici 0))
    (hp : 0 < η 0) (hc : ContinuousWithinAt η (Ici 0) 0) :
    Profile (extendProfile η) := by
  refine ⟨fun x => ha _ (le_max_right _ _),fun x y hxy =>
    hm (le_max_right x 0) (le_max_right y 0) (max_le_max hxy le_rfl),?_,?_⟩
  · simpa [extendProfile] using hp
  exact hc.congr (fun x hx => by simp [extendProfile,max_eq_left (show 0 ≤ x from hx)])
    (by simp [extendProfile])

/-- The printed moment condition, (K3) on p. 4. -/
def moment (η : ℝ → ℝ) (d : ℕ) :=
  IntegrableOn (fun r : ℝ => r^(d+1) * η r) (Ioi 0)

theorem radial_integrals (h : Profile η) (hd : 1 ≤ d) (hm : moment η d) :
    IntegrableOn (fun r : ℝ => r^(d-1) • η r) (Ioi 0) ∧
    IntegrableOn (fun r : ℝ => r^(d-1) • (r^2 * η r)) (Ioi 0) := by
  have he : d-1+2 = d+1 := by omega
  constructor
  · let g := (Ioc (0:ℝ) 1).indicator (fun _ => η 0)
    have hi : Integrable g volume := (integrableOn_const
      (s:=Ioc (0:ℝ) 1) (C:=η 0) (by simp)).integrable_indicator measurableSet_Ioc
    apply ((hi.integrableOn).add hm).mono' ((measurable_id.pow_const _).mul
      h.decreasing.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hx : 0 < r := hr
    have hn := h.nonneg r
    change ‖r^(d-1)*η r‖ ≤ g r + r^(d+1)*η r
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases h1 : r ≤ 1
    · simp only [g,indicator_of_mem (show r ∈ Ioc (0:ℝ) 1 from ⟨hx,h1⟩)]
      exact ((show r^(d-1)*η r ≤ η r from mul_le_of_le_one_left hn (pow_le_one₀ hx.le h1)).trans
        (h.decreasing hx.le)).trans (le_add_of_nonneg_right (show 0 ≤ r^(d+1)*η r by positivity))
    · simp only [g,indicator_of_notMem (show r ∉ Ioc (0:ℝ) 1 from fun h' => h1 h'.2), zero_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_not_ge h1)
        (show d-1 ≤ d+1 by omega)) hn
  · unfold moment at hm
    simpa only [smul_eq_mul,← mul_assoc,← pow_add,he] using hm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem kernel_data (h : Profile η) (hm : moment η (finrank ℝ E)) :
    Integrable (fun z : E => η ‖z‖) volume ∧
    Integrable (fun z : E => ‖z‖^2 * η ‖z‖) volume := by
  have h1 := radial_integrals h (show 1 ≤ finrank ℝ E from finrank_pos) hm
  exact ⟨(integrable_fun_norm_addHaar volume (f:=η)).mpr h1.1,
    (integrable_fun_norm_addHaar volume (f:=fun r => r^2 * η r)).mpr h1.2⟩

#print axioms from_radii
#print axioms radial_integrals
#print axioms kernel_data

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module

/-- The 2015 author manuscript, p. 8. Density values outside D carry
no data. No continuous extension to the boundary is required. -/
structure Region (D : Set E) (μ : Measure E) (ρ : E → ℝ) (a b : ℝ) : Prop where
  dimension : 2 ≤ finrank ℝ E
  domain : IsOpen D
  bounded : Bornology.IsBounded D
  connected : IsConnected D
  boundary : graphBoundary D (finrank ℝ E)
  continuous : ContinuousOn ρ D
  lower : 0 < a
  limits : ∀ x ∈ D, a ≤ ρ x ∧ ρ x ≤ b
  law : μ = volume.withDensity (fun x => ENNReal.ofReal (D.indicator ρ x))

omit [IsProbabilityMeasure μ] in
theorem Region.pos (h : Region D μ ρ a b) : 0 < b := by
  obtain ⟨x,hx⟩ := h.connected.nonempty
  exact h.lower.trans_le ((h.limits x hx).1.trans (h.limits x hx).2)

omit [IsProbabilityMeasure μ] in
theorem Region.cut (h : Region D μ ρ a b) : Measurable (D.indicator ρ) :=
  h.continuous.measurable_piecewise (g:=fun _ => 0) continuousOn_const
    h.domain.measurableSet

omit [IsProbabilityMeasure μ] in
theorem Region.concentrated (h : Region D μ ρ a b) : ∀ᵐ x ∂μ, x ∈ D := by
  have he := h.law
  rw [he,ae_withDensity_iff h.cut.ennreal_ofReal]
  exact Eventually.of_forall fun x hx => by
    by_contra hn
    exact hx (by simp [indicator_of_notMem hn])

omit [IsProbabilityMeasure μ] in
theorem Region.data (h : Region D μ ρ a b) :
    Density volume μ (D.indicator ρ) b := by
  refine ⟨h.cut,?_,?_,h.law,?_⟩
  · intro x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact h.lower.le.trans (h.limits x hx).1
    rw [indicator_of_notMem hx]
  · intro x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact (h.limits x hx).2
    rw [indicator_of_notMem hx]
    exact h.pos.le
  filter_upwards [h.concentrated] with x hx
  apply (h.continuous.continuousAt (h.domain.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [h.domain.mem_nhds hx] with y hy
  exact indicator_of_mem hy ρ

omit [IsProbabilityMeasure μ] in
theorem Region.bounds (h : Region D μ ρ a b) :
    ∀ᵐ x ∂volume, x ∈ D →
      ENNReal.ofReal a ≤ ENNReal.ofReal (D.indicator ρ x) ∧
      ENNReal.ofReal (D.indicator ρ x) ≤ ENNReal.ofReal b := by
  apply Eventually.of_forall
  intro x hx
  rw [indicator_of_mem hx]
  exact ⟨ENNReal.ofReal_le_ofReal (h.limits x hx).1,
    ENNReal.ofReal_le_ofReal (h.limits x hx).2⟩

theorem Region.balls (h : Region D μ ρ a b) : SmallBalls μ (finrank ℝ E) := by
  obtain ⟨t,e,ht,hcov,hLip⟩ :=
    h.boundary.finite_cover rfl h.domain h.connected.nonempty h.bounded
  obtain ⟨l,u,L,hW⟩ := charts_windows rfl hcov hLip
    (density_control h.law h.bounded h.lower h.pos h.bounds)
    h.lower h.pos h.concentrated h.bounded
  exact uniform_balls hW

#print axioms Region.pos
#print axioms Region.cut
#print axioms Region.concentrated
#print axioms Region.data
#print axioms Region.bounds
#print axioms Region.balls

end NonLocalLib.Application.G6.Physical
