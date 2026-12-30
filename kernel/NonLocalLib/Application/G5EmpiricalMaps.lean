module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.EssSup
public import NonLocalLib.Application.G5Local
public import NonLocalLib.Kernel.MatchSampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, transport maps for the empirical measures

García Trillos and Slepčev, Continuum limit of total variation on
point clouds, author manuscript (2014), p. 12, Theorem 2.5. Use one
law for all sample sizes. Equations (25) and (26) give bounds in
dimension two and in dimensions three and above, respectively.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Matching
open NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure E} {z : ι → E} {r : ℝ}

theorem within_enough [IsFiniteMeasure μ] {T : E → E} (h : within μ z r T) :
    enough μ z r := by
  intro s _
  let V := z '' (s : Set ι)
  have hm : MeasurableSet V := (s.finite_toSet.image z).measurableSet
  have h1 : equalMass ι (s : Set ι) ≤ μ (T ⁻¹' V) := by
    rw [h.1.measure_preimage hm.nullMeasurableSet,
      Measure.map_apply (measurable_of_countable z) hm]
    exact measure_mono (subset_preimage_image _ _)
  have h2 : T ⁻¹' V ≤ᵐ[μ] pool (fun i => closedBall (z i) r) s := by
    filter_upwards [h.2] with x hx
    rintro ⟨i,hi,hz⟩
    exact mem_pool.mpr ⟨i,hi,mem_closedBall.mpr (by rw [hz];exact hx)⟩
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (h1.trans (measure_mono_ae h2))
  rw [equalMass,smul_apply,smul_eq_mul,Measure.count_apply_finset,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    mul_comm] at h3
  rw [Finset.sum_const,nsmul_eq_mul]
  exact h3

/-- This criterion recovers labels even from a map whose target has
coincident sample points. It only assumes an atomless source. -/
theorem enough_iff [Nonempty ι] [StandardBorelSpace E] [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : enough μ z r ↔ ∃ T, within μ z r T := by
  constructor
  · intro hh
    obtain ⟨g,he⟩ := hh.assign
    exact ⟨_,he.map⟩
  rintro ⟨T,hT⟩
  exact within_enough hT

#print axioms within_enough
#print axioms enough_iff

end NonLocalLib.Application.G5.Matching

namespace NonLocalLib.Application.G5.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [StandardBorelSpace E] [NullSingletonClass μ]
    {z : ℕ → E} {r C : ℝ} {n : ℕ}

def cost (μ : Measure E) (T : E → E) := essSup (fun a => ENNReal.ofReal (dist (T a) a)) μ

/-- Exact labels for all sample sizes, with support in the finite cloud.
The only remaining radius condition is the family of union inequalities. -/
theorem cells_at_radius (hn : 0 < n) (hh : enough μ (fun i : Fin n => z i.val) r) :
    ∃ T, MeasurePreserving T μ ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (z i)) ∧
      (∀ a, ∃ i < n, T a = z i) ∧ cost μ T ≤ ENNReal.ofReal r := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let Y := fun i : Fin n => z i.val
  obtain ⟨g,hg⟩ := hh.assign
  have hm : ∀ i, μ {a | g a = i} = equalMass (Fin n) {i} := fun i =>
    hg.1.measure_preimage (measurableSet_singleton i).nullMeasurableSet
  have ht := G5Local.from_cells μ (equalMass (Fin n)) g Y Y (r:=r) (s:=0)
    hg.1.measurable hm hg.2 (fun i => by simp)
  rw [add_zero] at ht
  rw [← prefix_measure]
  refine ⟨_,ht.1,fun a => ⟨_,(g a).isLt,rfl⟩,essSup_le_of_ae_le _ ?_⟩
  filter_upwards [ht.2] with a ha
  exact ENNReal.ofReal_le_ofReal ((dist_comm _ a).le.trans ha)

omit [StandardBorelSpace E] [NullSingletonClass μ] [IsProbabilityMeasure μ] [BorelSpace E] in
theorem cost_le {T : E → E} (h : cost μ T ≤ ENNReal.ofReal r) (hr : 0 ≤ r) :
    ∀ᵐ x ∂μ, dist x (T x) ≤ r := by
  filter_upwards [ENNReal.ae_le_essSup (μ:=μ) (fun a => ENNReal.ofReal (dist (T a) a))]
    with x hx
  rw [dist_comm]
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp (hx.trans h)

theorem exact_ball_test (hn : 0 < n) (hr : 0 ≤ r) :
    enough μ (fun i : Fin n => z i.val) r ↔
    ∃ T, MeasurePreserving T μ ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (z i)) ∧
      (∀ a, ∃ i < n, T a = z i) ∧ cost μ T ≤ ENNReal.ofReal r := by
  refine ⟨cells_at_radius hn,?_⟩
  rintro ⟨T,hT,_,hc⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [enough_iff]
  refine ⟨T,?_,cost_le hc hr⟩
  rw [prefix_measure]
  exact hT

#print axioms cells_at_radius
#print axioms cost_le
#print axioms exact_ball_test

end NonLocalLib.Application.G5.Matching

namespace NonLocalLib.Application.G5.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [StandardBorelSpace E] [NullSingletonClass μ]
    {z : ℕ → E} {r C : ℝ} {n : ℕ}

def hasFamily (μ : Measure E) (z : ℕ → E) (l : ℕ → ℝ) (C : ℝ) :=
  ∃ T : ℕ → E → E, (∀ n : ℕ, 0 < n → MeasurePreserving (T n) μ
      ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (z i)) ∧
      ∀ a, ∃ i < n, T n a = z i) ∧
    (∀ᶠ n in atTop, cost μ (T n) ≤ ENNReal.ofReal (C*l n)) ∧
    limsup (fun n => (cost μ (T n)).toReal / l n) atTop ≤ C

theorem hasFamily_iff {l : ℕ → ℝ} (hc : 0 < C) (hl : ∀ᶠ n in atTop, 0 < l n) :
    hasFamily μ z l C ↔
      ∀ᶠ n in atTop, enough μ (fun i : Fin n => z i.val) (C*l n) := by
  constructor
  · rintro ⟨T,ht,he,_⟩
    filter_upwards [he,hl,eventually_gt_atTop (0:ℕ)] with n hn hl' hn'
    exact (exact_ball_test hn' (mul_pos hc hl').le).mpr ⟨_,(ht n hn').1,(ht n hn').2,hn⟩
  intro he
  have hx : ∀ᶠ n : ℕ in atTop, ∃ T, MeasurePreserving T μ
      ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (z i)) ∧
      (∀ a, ∃ i < n, T a = z i) ∧ cost μ T ≤ ENNReal.ofReal (C*l n) := by
    filter_upwards [he,hl,eventually_gt_atTop (0:ℕ)] with n hn hl' hn'
    exact (exact_ball_test hn' (mul_pos hc hl').le).mp hn
  obtain ⟨T,ht,hq⟩ := sequence_for_tail z (μ:=μ)
    (F:=fun n T => cost μ T ≤ ENNReal.ofReal (C*l n)) hx
  refine ⟨T,ht,hq,(ratio_envelope (a:=0) ?_).2.2⟩
  filter_upwards [hl,hq] with n hl' hq'
  refine ⟨div_nonneg ENNReal.toReal_nonneg hl'.le,(div_le_iff₀ hl').mpr ?_⟩
  exact (ENNReal.le_ofReal_iff_toReal_le
    (hq'.trans_lt ENNReal.ofReal_lt_top).ne (mul_pos hc hl').le).mp hq'

/-- Exact reduction of the sharp sample-map upper bound to simultaneous
finite ball-union tests. These inequalities must still be proved almost
surely at the stated radii, including the planar logarithmic rate. -/
theorem upper_iff_unions {X : Type*} [MeasurableSpace X] {P : Measure X}
    {Z : ℕ → X → E} (d : ℕ) (hc : 0 < C) :
    (∀ᵐ ω ∂P, hasFamily μ (fun i => Z i ω) (cloudRate d) C) ↔
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, enough μ (fun i : Fin n => Z i.val ω) (C*cloudRate d n) := by
  simp only [hasFamily_iff hc (positive_rate d)]

#print axioms hasFamily_iff
#print axioms upper_iff_unions

end NonLocalLib.Application.G5.Matching

namespace NonLocalLib.Application.G5.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {D : Set E} {r : ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Z : ℕ → X → E} {a b : ℝ}

/-- Equations (25) and (26). A deterministic constant works almost
surely for one sequence of maps indexed by all positive sample sizes. -/
theorem upper_sharp (hw : Draws P μ Z) (hd : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen D) (hc : IsConnected D) (hD : Bornology.IsBounded D)
    (hr : graphBoundary D (Module.finrank ℝ E)) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (he : μ = volume.withDensity ρ) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂volume, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P,
      hasFamily μ (fun i => Z i ω) (cloudRate (Module.finrank ℝ E)) C := by
  have : NullSingletonClass μ := by
    rw [he]
    exact ⟨fun x => (withDensity_absolutelyContinuous _ _) (measure_singleton x)⟩
  obtain ⟨C,hC,hs⟩ := hw.sharp_sampling hd ho hc hD hr hf he ha hb hh
  exact ⟨C,hC,(upper_iff_unions _ hC).mpr hs⟩

#print axioms upper_sharp

end NonLocalLib.Application.G5.Matching

namespace NonLocalLib.Application.G5.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {D : Set E} {μ ν : Measure E}
    {n : ℕ} {z : ℕ → E} {T : E → E} {r : ℝ}

theorem pick_ball (z : ℕ → E) (n : ℕ) (r : ℝ) :
    ∃ F : E → E, Measurable F ∧ (∀ x, F x = z 0 ∨ ∃ i < n, F x = z i) ∧
      ∀ x, (∃ i < n, dist (z i) x ≤ r) → dist (F x) x ≤ r := by
  induction n with
  | zero => exact ⟨fun _ => z 0,measurable_const,fun _ => .inl rfl,by simp⟩
  | succ n ih =>
    obtain ⟨F,hF,hh,hc⟩ := ih
    let A := {x : E | dist (z n) x ≤ r}
    have hm : MeasurableSet A := measurableSet_le
      (measurable_const.dist measurable_id) measurable_const
    refine ⟨A.piecewise (fun _ => z n) F,Measurable.piecewise hm measurable_const hF,?_,?_⟩
    · intro x
      by_cases hx : x ∈ A
      · exact .inr ⟨n,by omega,piecewise_eq_of_mem _ _ _ hx⟩
      rw [piecewise_eq_of_notMem _ _ _ hx]
      rcases hh x with h|⟨i,hi,he⟩
      · exact .inl h
      exact .inr ⟨i,by omega,he⟩
    intro x h
    by_cases hx : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact hx
    rw [piecewise_eq_of_notMem _ _ _ hx]
    obtain ⟨i,hi,he⟩ := h
    have hn : i ≠ n := by rintro rfl;exact hx he
    exact hc x ⟨i,by omega,he⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem closed_cover (z : ℕ → E) (n : ℕ) (r : ℝ) :
    IsClosed {x : E | ∃ i < n, dist (z i) x ≤ r} := by
  have he : {x : E | ∃ i < n, dist (z i) x ≤ r} =
      ⋃ i ∈ Finset.range n, closedBall (z i) r := by
    ext x;simp [mem_closedBall,dist_comm]
  rw [he]
  exact (Finset.finite_toSet _).isClosed_biUnion (fun _ _ => isClosed_closedBall)

#print axioms pick_ball
#print axioms closed_cover

end NonLocalLib.Application.G5.Matching

namespace NonLocalLib.Application.G5.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {D : Set E} {μ ν : Measure E}
    {n : ℕ} {z : ℕ → E} {T : E → E} {r : ℝ}

theorem pointwise_map (hD : IsOpen D)
    (hp : ∀ U : Set E, IsOpen U → U.Nonempty → U ⊆ D → 0 < μ.real U)
    (hn : 0 < n) (ht : MeasurePreserving T μ ν) (hz : ∀ x, ∃ i < n, T x = z i)
    (hr : 0 ≤ r) (hb : cost μ T ≤ ENNReal.ofReal r) :
    ∃ S : E → E, MeasurePreserving S μ ν ∧ (∀ x, ∃ i < n, S x = z i) ∧
      cost μ S ≤ ENNReal.ofReal r ∧ (∀ x ∈ D, dist (S x) x ≤ r) := by
  have ha : ∀ᵐ x ∂μ, dist (T x) x ≤ r := by
    filter_upwards [ENNReal.ae_le_essSup (μ:=μ) (fun x => ENNReal.ofReal (dist (T x) x))]
      with x hx
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp (hx.trans hb)
  let B := {x : E | ∃ i < n, dist (z i) x ≤ r}
  have hc : D ⊆ B := by
    intro x hx
    by_contra hn'
    have hu := hp (D \ B) (hD.sdiff (closed_cover z n r)) ⟨x,hx,hn'⟩ sdiff_subset
    have hv : ∀ᵐ x ∂μ, x ∉ D \ B := by
      filter_upwards [ha] with x hx
      obtain ⟨i,hi,he⟩ := hz x
      exact fun hu => hu.2 ⟨i,hi,by rwa [← he]⟩
    have h0 : μ (D \ B) = 0 := by simpa only [ae_iff,not_not,ofPred_mem_eq] using hv
    simp [Measure.real,h0] at hu
  obtain ⟨F,hF,hz',hF'⟩ := pick_ball z n r
  let A := {x : E | dist (T x) x ≤ r}
  have hA : MeasurableSet A := measurableSet_le (ht.measurable.dist measurable_id) measurable_const
  let S := A.piecewise T F
  have he : S =ᵐ[μ] T := ha.mono fun _ hx => piecewise_eq_of_mem _ _ _ hx
  refine ⟨S,⟨Measurable.piecewise hA ht.measurable hF,(Measure.map_congr he).trans ht.map_eq⟩,
    ?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ A
    · rw [show S x = T x from piecewise_eq_of_mem _ _ _ hx]
      exact hz x
    rw [show S x = F x from piecewise_eq_of_notMem _ _ _ hx]
    exact (hz' x).elim (fun h => ⟨0,hn,h⟩) id
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [he,ha] with x hx hx'
    rw [hx]
    exact ENNReal.ofReal_le_ofReal hx'
  · intro x hx
    by_cases hu : x ∈ A
    · rw [show S x = T x from piecewise_eq_of_mem _ _ _ hu]
      exact hu
    rw [show S x = F x from piecewise_eq_of_notMem _ _ _ hu]
    exact hF' x (hc hx)

#print axioms pointwise_map

end NonLocalLib.Application.G5.Matching

namespace NonLocalLib.Application.G5.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {D : Set E} {r : ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Z : ℕ → X → E} {a b : ℝ}

/-- Theorem 2.5, (25) and (26). The chosen Borel representatives
also satisfy the eventual estimate simultaneously at every point of D. -/
theorem theorem25 (hw : Draws P μ Z) (hd : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen D) (hc : IsConnected D) (hD : Bornology.IsBounded D)
    (hr : graphBoundary D (Module.finrank ℝ E)) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (he : μ = volume.withDensity ρ) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂volume, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P,
      ∃ T : ℕ → E → E, (∀ n > 0, MeasurePreserving (T n) μ
        ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (Z i ω)) ∧
        MapsTo (T n) D D ∧ ∀ x, ∃ i < n, T n x = Z i ω) ∧
      (∀ᶠ n in atTop, ∀ x ∈ D, dist (T n x) x ≤ C * cloudRate (Module.finrank ℝ E) n) ∧
      limsup (fun n => (cost μ (T n)).toReal / cloudRate (Module.finrank ℝ E) n) atTop ≤ C := by
  have : NullSingletonClass μ := by
    rw [he]
    exact ⟨fun x => (withDensity_absolutelyContinuous _ _) (measure_singleton x)⟩
  have hp (U : Set E) (hU : IsOpen U) (hn : U.Nonempty) (hs : U ⊆ D) : 0 < μ.real U := by
    have h0 := ENNReal.toReal_pos (hU.measure_pos volume hn).ne'
      ((hD.subset hs).measure_lt_top.ne)
    exact (mul_pos ha h0).trans_le (density_control he hD ha hb hh U hU.measurableSet hs).1
  obtain ⟨C,hC,hs⟩ := upper_sharp hw hd ho hc hD hr hf he ha hb hh
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,hw.stays hf] with ω hω hZ
  obtain ⟨U,hu,hq,_⟩ := hω
  let l := cloudRate (Module.finrank ℝ E)
  let F := fun n (T : E → E) => cost μ T ≤ ENNReal.ofReal (C*l n) ∧
    ∀ x ∈ D, dist (T x) x ≤ C*l n
  have hl : ∀ᶠ n in atTop, 0 < l n := positive_rate _
  have hv : ∀ᶠ n : ℕ in atTop, ∃ T, MeasurePreserving T μ
      ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (Z i ω)) ∧
      (∀ x, ∃ i < n, T x = Z i ω) ∧ F n T := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hq,hl] with n hn hn' hpos
    exact pointwise_map (z:=fun i => Z i ω) ho hp hn (hu n hn).1 (hu n hn).2
      (mul_pos hC hpos).le hn'
  obtain ⟨T,ht,hg⟩ := sequence_for_tail (fun i => Z i ω) (μ:=μ) (F:=F) hv
  refine ⟨T,?_,hg.mono (fun _ h => h.2),(ratio_envelope (a:=0) ?_).2.2⟩
  · intro n hn
    refine ⟨(ht n hn).1,?_,(ht n hn).2⟩
    intro x _
    obtain ⟨i,_,hi⟩ := (ht n hn).2 x
    rw [hi]
    exact hZ i
  filter_upwards [hl,hg] with n hl' hq'
  refine ⟨div_nonneg ENNReal.toReal_nonneg hl'.le,(div_le_iff₀ hl').mpr ?_⟩
  exact (ENNReal.le_ofReal_iff_toReal_le
    (hq'.1.trans_lt ENNReal.ofReal_lt_top).ne (mul_pos hC hl').le).mp hq'.1

#print axioms theorem25

end NonLocalLib.Application.G5.Matching

namespace NonLocalLib.Application.G5.Matching
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {D : Set E} {r : ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Z : ℕ → X → E} {a b : ℝ}

-- claim: G5-t2-5@1
/-- Theorem 2.5 in all positive dimensions. The rate applies only in
dimensions two and above. Even in dimension one every positive sample
size admits a Borel map with the requested empirical distribution. -/
theorem theorem25_all (hw : Draws P μ Z)
    (ho : IsOpen D) (hc : IsConnected D) (hD : Bornology.IsBounded D)
    (hr : graphBoundary D (Module.finrank ℝ E)) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (he : μ = volume.withDensity ρ) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂volume, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P,
      ∃ T : ℕ → E → E, (∀ n > 0, MeasurePreserving (T n) μ
        ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (Z i ω)) ∧
        MapsTo (T n) D D ∧ ∀ x, ∃ i < n, T n x = Z i ω) ∧
      (2 ≤ Module.finrank ℝ E →
        (∀ᶠ n in atTop, ∀ x ∈ D, dist (T n x) x ≤ C * cloudRate (Module.finrank ℝ E) n) ∧
        limsup (fun n : ℕ =>
          (n:ℝ) ^ (Module.finrank ℝ E:ℝ)⁻¹ * (cost μ (T n)).toReal /
          (Real.log n) ^ (if Module.finrank ℝ E = 2 then (3/4:ℝ) else
            (Module.finrank ℝ E:ℝ)⁻¹)) atTop ≤ C) := by
  by_cases hd : 2 ≤ Module.finrank ℝ E
  · obtain ⟨C,hC,hq⟩ := theorem25 hw hd ho hc hD hr hf he ha hb hh
    refine ⟨C,hC,?_⟩
    filter_upwards [hq] with ω hω
    obtain ⟨T,hT,hx,hl⟩ := hω
    refine ⟨T,hT,fun _ => ⟨hx,?_⟩⟩
    simpa only [cloudRate,div_div_eq_mul_div,mul_comm] using hl
  have : NullSingletonClass μ := by
    rw [he]
    exact ⟨fun x => (withDensity_absolutelyContinuous _ _) (measure_singleton x)⟩
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [hw.stays hf] with ω hs
  obtain ⟨T,hT,_⟩ := sequence_for_tail (μ:=μ) (fun i => Z i ω) (F:=fun _ _ => True)
    ((eventually_gt_atTop (0:ℕ)).mono fun n hn => by
      obtain ⟨T,h,h'⟩ := initial_cloud (μ:=μ) (fun i => Z i ω) hn
      exact ⟨T,h,h',trivial⟩)
  refine ⟨T,?_,fun h => False.elim (hd h)⟩
  intro n hn
  refine ⟨(hT n hn).1,?_,(hT n hn).2⟩
  intro x _
  obtain ⟨i,_,hi⟩ := (hT n hn).2 x
  rw [hi]
  exact hs i

#print axioms theorem25_all

end NonLocalLib.Application.G5.Matching
