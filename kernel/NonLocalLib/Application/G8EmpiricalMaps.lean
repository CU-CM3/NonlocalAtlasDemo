module

public import NonLocalLib.Application.G8VoidsMaps
public import NonLocalLib.Kernel.MatchSampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8, two-sided displacement for one sequence of transport maps

Calder and Slepčev, arXiv:1810.04351v2 (2019), pp. 34–35, Theorem
A.3. Swap equal-mass cells to attain a two-sided bound on one sequence
of maps. The lower estimate concerns these maps. It places no lower
bound on the infimum of all admissible costs.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure E} {z : ι → E} {g : E → ι} {r δ : ℝ}

theorem permutes_mass (σ : Equiv.Perm ι) : MeasurePreserving σ (equalMass ι) (equalMass ι) := by
  have hm := measurable_of_countable (σ : ι → ι)
  refine ⟨hm,Measure.ext_of_singleton fun i => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton i)]
  have he : σ ⁻¹' ({i} : Set ι) = {σ.symm i} := by
    ext j
    exact σ.eq_symm_apply.symm
  rw [he,equal_singleton,equal_singleton]

omit [BorelSpace E] in
theorem exchange (h : allocation μ z r g) (i j : ι) (hb : dist (z i) (z j) ≤ δ)
    (hd : 0 ≤ δ) : allocation μ z (r + δ) (Equiv.swap i j ∘ g) := by
  refine ⟨(permutes_mass _).comp h.1,?_⟩
  filter_upwards [h.2] with x hx
  refine (dist_triangle x (z (g x)) _).trans (add_le_add hx ?_)
  simp only [Function.comp_apply,Equiv.swap_apply_def]
  by_cases hi : g x = i
  · simp [hi,hb]
  by_cases hj : g x = j
  · rw [ite_eq_right hi,ite_eq_left hj,hj,dist_comm]
    exact hb
  simpa [hi,hj] using hd

omit [MetricSpace E] [BorelSpace E] in
theorem positive_cell (h : MeasurePreserving g μ (equalMass ι)) (i : ι) :
    0 < μ {x | g x = i} := by
  change 0 < μ (g ⁻¹' {i})
  rw [h.measure_preimage (measurableSet_singleton i).nullMeasurableSet,equal_singleton]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

omit [MetricSpace E] [BorelSpace E] in
theorem meet {S : Set E} {p : E → Prop} (hs : 0 < μ S) (hp : ∀ᵐ x ∂μ, p x) :
    ∃ x ∈ S, p x := by
  by_contra! he
  apply hs.ne'
  exact measure_mono_null (fun x hx => he x hx) (ae_iff.mp hp)

#print axioms permutes_mass
#print axioms exchange
#print axioms positive_cell
#print axioms meet

end NonLocalLib.Application.G8.Matching

namespace NonLocalLib.Application.G8.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure E} {z : ι → E} {g : E → ι} {r δ : ℝ}

omit [BorelSpace E] [MeasurableSingletonClass ι] in
theorem two_labels (h : allocation μ z r g) {x y : E}
    (hx : 0 < μ (ball x r)) (hy : 0 < μ (ball y r))
    (hxy : dist x y = 6 * r) :
    ∃ i j, 2 * r ≤ dist (z i) (z j) ∧ dist (z i) (z j) ≤ 10 * r := by
  obtain ⟨a,ha,ha'⟩ := meet hx h.2
  obtain ⟨b,hb,hb'⟩ := meet hy h.2
  have h1 : dist (z (g a)) x ≤ r + r := by
    apply (dist_triangle _ a _).trans
    exact add_le_add ((dist_comm _ a).le.trans ha') (mem_ball.mp ha).le
  have h2 : dist (z (g b)) y ≤ r + r := by
    apply (dist_triangle _ b _).trans
    exact add_le_add ((dist_comm _ b).le.trans hb') (mem_ball.mp hb).le
  refine ⟨g a,g b,?_,?_⟩
  · have h3 := dist_triangle x (z (g a)) y
    rw [dist_comm x (z (g a))] at h3
    linarith [dist_triangle (z (g a)) (z (g b)) y]
  have h3 := dist_triangle x y (z (g b))
  rw [dist_comm y] at h3
  linarith [dist_triangle (z (g a)) x (z (g b))]

omit [BorelSpace E] in
theorem exchanged_cost (h : allocation μ z r g) {x y : E} (hr : 0 ≤ r)
    (hx : 0 < μ (ball x r)) (hy : 0 < μ (ball y r)) (hxy : dist x y = 6 * r) :
    ∃ u, allocation μ z (11 * r) u ∧ ¬ ∀ᵐ a ∂μ, dist a (z (u a)) < r := by
  obtain ⟨i,j,hL,hU⟩ := two_labels h hx hy hxy
  refine ⟨Equiv.swap i j ∘ g,?_,?_⟩
  · exact (show r + 10 * r = 11*r by ring) ▸ exchange h i j hU (by positivity)
  intro hn
  obtain ⟨a,ha,ha',he⟩ := meet (positive_cell h.1 i) (h.2.and hn)
  change g a = i at ha
  rw [ha] at ha'
  simp only [Function.comp_apply,ha,Equiv.swap_apply_left] at he
  have hh := dist_triangle (z i) a (z j)
  rw [dist_comm _ a] at hh
  linarith

#print axioms two_labels
#print axioms exchanged_cost

end NonLocalLib.Application.G8.Matching

namespace NonLocalLib.Application.G8.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Application.G8.Voids
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {D : Set E} {r : ℝ}

theorem law_no_atoms (he : μ = volume.withDensity ρ) : NullSingletonClass μ := by
  subst μ
  exact ⟨fun x => (withDensity_absolutelyContinuous _ _) (measure_singleton x)⟩

omit [Nontrivial E] in
theorem open_mass (he : μ = volume.withDensity ρ) (hm : Measurable ρ)
    (hp : ∀ᵐ x ∂volume, x ∈ D → 0 < ρ x)
    {U : Set E} (hu : IsOpen U) (hn : U.Nonempty) (hs : U ⊆ D) :
    0 < μ U := by
  subst μ
  by_contra! h
  have hn' : ∀ᵐ x ∂volume.withDensity ρ, x ∉ U := by
    simpa [ae_iff] using nonpos_iff_eq_zero.mp h
  rw [ae_withDensity_iff hm] at hn'
  have hz : ∀ᵐ x ∂volume, x ∉ U := by
    filter_upwards [hp,hn'] with x hx he
    exact fun hU => he (hx (hs hU)).ne' hU
  have : volume U = 0 := by simpa [ae_iff] using hz
  exact (hu.measure_pos volume hn).ne' this

theorem nearby_balls (he : μ = volume.withDensity ρ) (hm : Measurable ρ)
    (hp : ∀ᵐ x ∂volume, x ∈ D → 0 < ρ x)
    (ho : IsOpen D) (hn : D.Nonempty) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioo 0 δ, ∃ x y : E, 0 < μ (ball x r) ∧
      0 < μ (ball y r) ∧ dist x y = 6 * r := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨R,hR,hb⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  have hn := norm_pos_iff.mpr hv
  refine ⟨R/7,by positivity,?_⟩
  rintro r ⟨hr,hr'⟩
  let y := x + (6*r/‖v‖) • v
  have hd : dist x y = 6*r := by
    dsimp [y]
    rw [dist_self_add_right,norm_smul_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']
  refine ⟨x,y,open_mass he hm hp isOpen_ball (nonempty_ball.mpr hr) ?_,
    open_mass he hm hp isOpen_ball (nonempty_ball.mpr hr) ?_,hd⟩
  · exact (ball_subset_ball (by linarith)).trans hb
  intro z hz
  apply hb
  rw [mem_ball] at hz ⊢
  have ht := dist_triangle z y x
  rw [dist_comm y x] at ht
  linarith

#print axioms law_no_atoms
#print axioms open_mass
#print axioms nearby_balls

end NonLocalLib.Application.G8.Matching

namespace NonLocalLib.Application.G8.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Application.G8.Voids
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {D : Set E} {r : ℝ}

omit [Nontrivial E] in
theorem exact_cost {n : ℕ} (z : ℕ → E) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hn : 0 < n) (hr : 0 < r)
    (hh : enough μ (fun i : Fin n => z i.val) r)
    (hb : ∃ x y, 0 < μ (ball x r) ∧ 0 < μ (ball y r) ∧ dist x y = 6 * r) :
    ∃ T, MeasurePreserving T μ (empirical z n) ∧ (∀ a, ∃ i < n, T a = z i) ∧
      ENNReal.ofReal r ≤ displacement μ T ∧ displacement μ T ≤ ENNReal.ofReal (11 * r) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨g,hg⟩ := hh.assign
  obtain ⟨x,y,hx,hy,he⟩ := hb
  obtain ⟨u,hu,hl⟩ := exchanged_cost hg hr.le hx hy he
  let T := fun x => z (u x).val
  have hmu : MeasurePreserving T μ (empirical z n) := by
    rw [empirical,← prefix_measure]
    exact hu.map.1
  refine ⟨T,hmu,fun a => ⟨(u a).val,(u a).isLt,rfl⟩,?_,?_⟩
  · by_contra! h
    apply hl
    filter_upwards [ENNReal.ae_le_essSup (μ:=μ) (fun a => ENNReal.ofReal (dist (T a) a))]
      with a ha
    rw [dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp (ha.trans_lt h)
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hu.2] with a ha
  exact ENNReal.ofReal_le_ofReal ((dist_comm (T a) a).le.trans ha)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
theorem cost_ratio {T : E → E} {b C : ℝ} (hb : 0 < b) (hc : 0 < C)
    (hl : ENNReal.ofReal (C*b) ≤ displacement μ T)
    (hu : displacement μ T ≤ ENNReal.ofReal (11 * (C*b))) :
    C ≤ (displacement μ T).toReal / b ∧ (displacement μ T).toReal / b ≤ 11*C := by
  have hn := hu.trans_lt ENNReal.ofReal_lt_top
  rw [le_div_iff₀ hb,div_le_iff₀ hb,mul_assoc]
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hn.ne).mp hl,
    (ENNReal.le_ofReal_iff_toReal_le hn.ne (by positivity)).mp hu⟩

#print axioms exact_cost
#print axioms cost_ratio

end NonLocalLib.Application.G8.Matching

namespace NonLocalLib.Application.G8.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Application.G8.Voids
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {D : Set E} {r : ℝ}

/-- A sequence selected for both inequalities. The lower estimate is for
these maps, not for the infimum of all transport costs. The input is the
upper ball-union bound, with no distinctness requirement on samples. -/
theorem both_sides [IsProbabilityMeasure μ] (he : μ = volume.withDensity ρ)
    (hm : Measurable ρ) (hp : ∀ᵐ x ∂volume, x ∈ D → 0 < ρ x)
    (ho : IsOpen D) (hn : D.Nonempty)
    (z : ℕ → E) {C : ℝ} (hc : 0 < C) {l : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < l n)
    (hh : ∀ᶠ n in atTop, enough μ (fun i : Fin n => z i.val) (C*l n)) :
    ∃ T : ℕ → E → E, (∀ n > 0, MeasurePreserving (T n) μ (empirical z n) ∧
      ∀ a, ∃ i < n, T n a = z i) ∧
      (∀ᶠ n in atTop, ENNReal.ofReal (C*l n) ≤ displacement μ (T n) ∧
        displacement μ (T n) ≤ ENNReal.ofReal (11*(C*l n))) ∧
      let q := fun n => (displacement μ (T n)).toReal / l n
      C ≤ liminf q atTop ∧ liminf q atTop ≤ limsup q atTop ∧ limsup q atTop ≤ 11*C := by
  have : NullSingletonClass μ := law_no_atoms he
  obtain ⟨δ,hδ,hgeo⟩ := nearby_balls he hm hp ho hn
  have hu : ∀ᶠ n in atTop, C*l n < δ := by
    have ht : Tendsto (fun n => C*l n) atTop (𝓝 0) := by simpa using hl.const_mul C
    exact ht.eventually (gt_mem_nhds hδ)
  let F := fun n (T : E → E) => ENNReal.ofReal (C*l n) ≤ displacement μ T ∧
    displacement μ T ≤ ENNReal.ofReal (11*(C*l n))
  have hs : ∀ᶠ n in atTop, ∃ T, MeasurePreserving T μ (empirical z n) ∧
      (∀ a, ∃ i < n, T a = z i) ∧ F n T := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hu,hb,hh] with n hn hu' hb' hh'
    exact exact_cost z hn (mul_pos hc hb') hh' (hgeo _ ⟨mul_pos hc hb',hu'⟩)
  obtain ⟨T,ht,hq⟩ := sequence_for_tail (μ:=μ) z (F:=F) hs
  refine ⟨T,ht,hq,ratio_envelope ?_⟩
  filter_upwards [hb,hq] with n hl' hh'
  exact cost_ratio hl' hc hh'.1 hh'.2

#print axioms both_sides

end NonLocalLib.Application.G8.Matching

namespace NonLocalLib.Application.G8.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Application.G8.Voids
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {D : Set E} {r : ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Z : ℕ → X → E} {a b : ℝ}

/-- The two-sided assertion (83). Both inequalities refer to the
same sequence of maps, with constants independent of the sample. -/
theorem comparable_sharp (hw : Draws P μ Z) (hd : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen D) (hc : IsConnected D) (hD : Bornology.IsBounded D)
    (hr : graphBoundary D (Module.finrank ℝ E)) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (he : μ = volume.withDensity ρ) (hm : Measurable ρ) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂volume, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P, ∃ T : ℕ → E → E,
      (∀ n > 0, MeasurePreserving (T n) μ (empirical (fun i => Z i ω) n) ∧
        ∀ x, ∃ i < n, T n x = Z i ω) ∧
      let q := fun n => (displacement μ (T n)).toReal / cloudRate (Module.finrank ℝ E) n
      C ≤ liminf q atTop ∧ liminf q atTop ≤ limsup q atTop ∧ limsup q atTop ≤ 11*C := by
  have hp : ∀ᵐ x ∂volume, x ∈ D → 0 < ρ x :=
    hh.mono fun _ h hx => (ENNReal.ofReal_pos.mpr ha).trans_le (h hx).1
  obtain ⟨C,hC,hs⟩ := hw.sharp_sampling hd ho hc hD hr hf he ha hb hh
  refine ⟨C,hC,?_⟩
  filter_upwards [hs] with ω hω
  obtain ⟨T,ht,_,ht'⟩ := both_sides he hm hp ho hc.nonempty (fun i => Z i ω) hC
    (vanishing_rate Module.finrank_pos) (positive_rate _) hω
  exact ⟨T,ht,ht'⟩

#print axioms comparable_sharp

end NonLocalLib.Application.G8.Matching

namespace NonLocalLib.Application.G8.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Application.G8.Voids
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {D : Set E} {r : ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Z : ℕ → X → E} {a b : ℝ}

omit [Nontrivial E] [IsProbabilityMeasure μ] in
theorem same_displacement (he : μ = volume.withDensity ρ) (hm : Measurable ρ)
    (hp : ∀ᵐ x ∂volume, x ∈ D → 0 < ρ x) (ho : IsOpen D) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (T : E → E) : displacement (volume.restrict D) T = displacement μ T := by
  let f := fun x => ENNReal.ofReal (dist (T x) x)
  apply le_antisymm
  · refine essSup_le_of_ae_le _ ?_
    have ha := ENNReal.ae_le_essSup (μ:=μ) f
    rw [he,ae_withDensity_iff hm] at ha
    change ∀ᵐ x ∂volume.restrict D, f x ≤ essSup f μ
    rw [he,ae_restrict_iff' ho.measurableSet]
    filter_upwards [ha,hp] with x hx hp' hx'
    exact hx (hp' hx').ne'
  refine essSup_le_of_ae_le _ ?_
  have ha := ENNReal.ae_le_essSup (μ:=volume.restrict D) f
  rw [ae_restrict_iff' ho.measurableSet] at ha
  have hab : μ ≪ (volume : Measure E) := he ▸ withDensity_absolutelyContinuous _ _
  filter_upwards [hab.ae_le ha,hf] with x hx hD
  exact hx hD

/-- Theorem A.3, including (83) for both dimension ranges.
The norm is the essential supremum for Lebesgue measure on the domain.
The same sequence satisfies both inequalities. -/
theorem theoremA3 (hw : Draws P μ Z) (hd : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen D) (hc : IsConnected D) (hD : Bornology.IsBounded D)
    (hr : graphBoundary D (Module.finrank ℝ E)) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (he : μ = volume.withDensity ρ) (hm : Measurable ρ) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂volume, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P, ∃ T : ℕ → E → E,
      (∀ n > 0, MeasurePreserving (T n) μ (empirical (fun i => Z i ω) n) ∧
        ∀ x, ∃ i < n, T n x = Z i ω) ∧
      (∀ n > 0, MapsTo (T n) D D) ∧
      let q := fun n => (displacement (volume.restrict D) (T n)).toReal /
        cloudRate (Module.finrank ℝ E) n
      C ≤ liminf q atTop ∧ liminf q atTop ≤ limsup q atTop ∧ limsup q atTop ≤ 11*C := by
  have hp : ∀ᵐ x ∂volume, x ∈ D → 0 < ρ x :=
    hh.mono fun _ h hx => (ENNReal.ofReal_pos.mpr ha).trans_le (h hx).1
  obtain ⟨C,hC,hs⟩ := comparable_sharp hw hd ho hc hD hr hf he hm ha hb hh
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,hw.stays hf] with ω hω hZ
  obtain ⟨T,ht,hq⟩ := hω
  refine ⟨T,ht,?_,?_⟩
  · intro n hn x _
    obtain ⟨i,_,hi⟩ := (ht n hn).2 x
    rw [hi]
    exact hZ i
  simpa only [same_displacement he hm hp ho hf] using hq

#print axioms same_displacement
#print axioms theoremA3

end NonLocalLib.Application.G8.Matching

namespace NonLocalLib.Application.G8.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Application.G8.Voids
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {D : Set E} {r : ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Z : ℕ → X → E} {a b : ℝ}

-- claim: G8-ta-3@1
/-- Theorem A.3 with an almost everywhere measurable density. Each
displacement is finite before passage to real numbers. Both inequalities
in (83) hold for the same maps. -/
theorem theoremA3_density (hw : Draws P μ Z) (hd : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen D) (hc : IsConnected D) (hD : Bornology.IsBounded D)
    (hr : graphBoundary D (Module.finrank ℝ E)) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (he : μ = volume.withDensity ρ) (hm : AEMeasurable ρ volume) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂volume, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P, ∃ T : ℕ → E → E,
      (∀ n > 0, MeasurePreserving (T n) μ (empirical (fun i => Z i ω) n) ∧
        ∀ x, ∃ i < n, T n x = Z i ω) ∧
      (∀ n > 0, MapsTo (T n) D D) ∧
      (∀ n > 0, displacement (volume.restrict D) (T n) ≠ ∞) ∧
      let q := fun n => (displacement (volume.restrict D) (T n)).toReal /
        cloudRate (Module.finrank ℝ E) n
      C ≤ liminf q atTop ∧ liminf q atTop ≤ limsup q atTop ∧ limsup q atTop ≤ 11*C := by
  have he' : μ = volume.withDensity (hm.mk ρ) := he.trans (withDensity_congr_ae hm.ae_eq_mk)
  have hh' : ∀ᵐ x ∂volume, x ∈ D → ENNReal.ofReal a ≤ hm.mk ρ x ∧
      hm.mk ρ x ≤ ENNReal.ofReal b := by
    filter_upwards [hh,hm.ae_eq_mk] with x hx hx'
    rwa [← hx']
  obtain ⟨C,hC,hg⟩ := theoremA3 hw hd ho hc hD hr hf he' hm.measurable_mk ha hb hh'
  refine ⟨C,hC,?_⟩
  filter_upwards [hg] with ω hω
  obtain ⟨T,ht,hd',hg'⟩ := hω
  refine ⟨T,ht,hd',?_,hg'⟩
  intro n hn
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r:=diam D))
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact ENNReal.ofReal_le_ofReal (dist_le_diam_of_mem hD (hd' n hn hx) hx)

#print axioms theoremA3_density

end NonLocalLib.Application.G8.Matching
