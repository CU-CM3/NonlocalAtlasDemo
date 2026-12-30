module

public import NonLocalLib.Kernel.MatchWindows
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive mass across cuts between overlapping cells
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

def weight (e : ι → Grid d ≃ₜ E) (i : ι) (q : Address d k) : E → ℝ :=
  ((e i).symm ⁻¹' tile q).indicator (portion (patch e) i)

omit [Nonempty ι] in
theorem weight_part (e : ι → Grid d ≃ₜ E) (i : ι) (q : Address d k) :
    Part (weight e i q) := by
  have h := portion_part (fun j => (patch_open e j).measurableSet) i
  refine ⟨h.measurable.indicator ((e i).symm.measurable (measurable_block _ _)),
    fun x => indicator_nonneg (fun _ _ => h.lower _) x,fun x => ?_⟩
  by_cases hx : x ∈ (e i).symm ⁻¹' tile q
  · simpa only [weight,indicator_of_mem hx] using h.upper x
  · simp only [weight,indicator_of_notMem hx,zero_le_one]

omit [MetricSpace E] [BorelSpace E] [Nonempty ι] in
theorem portion_mass (hm : ∀ j, MeasurableSet (U j)) (i : ι) (hS : MeasurableSet S) :
    (Fintype.card ι:ℝ)⁻¹ * μ.real (S ∩ U i) ≤ share μ (portion U i) S ∧
      share μ (portion U i) S ≤ μ.real (S ∩ U i) := by
  have hpart := portion_part hm i
  have he : share μ (portion U i) S = ∫ x in S ∩ U i, portion U i x ∂μ := by
    rw [← setIntegral_indicator (hm i)]
    refine setIntegral_congr_fun hS fun x _ => ?_
    by_cases hx : x ∈ U i <;> simp [portion,hx]
  rw [he]
  constructor
  · have hl := setIntegral_mono_on (μ:=μ) (integrable_const _).integrableOn
      hpart.integrable.integrableOn (hS.inter (hm i)) (fun _ h => (portion_bounds h.2).1)
    simpa [setIntegral_const,mul_comm] using hl
  have hu := setIntegral_mono_on (μ:=μ) hpart.integrable.integrableOn
    (integrable_const _).integrableOn (hS.inter (hm i)) (fun x _ => hpart.upper x)
  simpa [setIntegral_const] using hu

omit [Nonempty ι] in
theorem Windows.subdivision (h : Windows μ D e a b L) (i : ι) (q : Address d k) :
    matched μ (weight e i q) volume (tile q) (e i) ((Fintype.card ι:ℝ)⁻¹*a) b := by
  intro S hs
  have ht : MeasurableSet (tile q) := measurable_block _ _
  have hp := portion_mass (μ:=μ) (fun j => (patch_open e j).measurableSet)
    i (hs.inter ((e i).symm.measurable ht))
  have hv := h.cell_volume i ht (tile_sub q) hs
  rw [share,weight,setIntegral_indicator ((e i).symm.measurable ht),mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hv.1 (by positivity)).trans hp.1,hp.2.trans hv.2⟩

#print axioms weight_part
#print axioms portion_mass
#print axioms Windows.subdivision

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] [Fintype ι] [IsProbabilityMeasure μ] in
theorem Windows.window (h : Windows μ D e a b L) (i : ι) :
    matched μ ((patch e i).indicator (fun _ => 1)) volume (block 0 1)
      (e i) a b := by
  intro S hS
  have hc : patch e i ⊆ (e i).symm ⁻¹' block 0 1 :=
    fun _ hx => core_sub _ (in_patch.mp hx)
  have hv := h.cell_volume i (measurable_block 0 1) (Subset.refl _) hS
  rw [inter_assoc,inter_eq_self_of_subset_right hc] at hv
  simpa [share,setIntegral_indicator (patch_open e i).measurableSet,setIntegral_const] using hv

omit [Nonempty ι] [Fintype ι] [IsProbabilityMeasure μ] in
theorem Windows.window_cross (h : Windows μ D e a b L) (i : ι)
    (hr : 0 ≤ r) (hS : MeasurableSet S) (hV : MeasurableSet V)
    (hs : thickens S V (conductor b a L d*r)) :
    4*r*min (μ.real (S ∩ patch e i)) (μ.real (Vᶜ ∩ patch e i)) ≤
      μ.real ((V \ S) ∩ patch e i) := by
  have h1 : (0:ℝ) < 1 := zero_lt_one
  have hw := (h.window i).cross h.lower h.upper h.bound h1 (convex_block _ _)
    (block_distance _ h1.le) (measurable_block _ _) (block_finite _ _)
    (fun _ _ _ _ => h.speed i _ _) (e i).measurable hr hS hV
    (by simpa [Grid] using hs)
  simpa [share,setIntegral_indicator (patch_open e i).measurableSet,setIntegral_const] using hw

#print axioms Windows.window
#print axioms Windows.window_cross

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nonempty ι] in
theorem adjacent (h : IsPreconnected D) (hu : D = ⋃ i, U i)
    (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty)
    (p : ι → Prop) (hp : ∃ i, p i) (hq : ∃ i, ¬ p i) :
    ∃ i j, p i ∧ ¬ p j ∧ (U i ∩ U j).Nonempty := by
  let A := ⋃ i, ⋃ _ : p i, U i
  let B := ⋃ i, ⋃ _ : ¬ p i, U i
  have hA : IsOpen A := isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i
  have hB : IsOpen B := isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i
  have hc : D ⊆ A ∪ B := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hu ▸ hx : x ∈ ⋃ i, U i)
    by_cases hi' : p i
    · exact .inl (mem_iUnion₂.mpr ⟨i,hi',hi⟩)
    · exact .inr (mem_iUnion₂.mpr ⟨i,hi',hi⟩)
  have hsub (i : ι) : U i ⊆ D := hu.symm ▸ subset_iUnion U i
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  obtain ⟨x,hx⟩ := hn i
  obtain ⟨y,hy⟩ := hn j
  obtain ⟨z,_,hz,hz'⟩ := h A B hA hB hc
    ⟨x,hsub _ hx,mem_iUnion₂.mpr ⟨i,hi,hx⟩⟩
    ⟨y,hsub _ hy,mem_iUnion₂.mpr ⟨j,hj,hy⟩⟩
  obtain ⟨u,hu',hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨v,hv,hz'⟩ := mem_iUnion₂.mp hz'
  exact ⟨u,v,hu',hv,z,hz,hz'⟩

omit [BorelSpace E] [IsProbabilityMeasure μ] in
theorem Windows.overlap (h : Windows μ D e a b L) :
    ∃ g > (0:ℝ), ∀ i j, (patch e i ∩ patch e j).Nonempty →
      g ≤ μ.real (patch e i ∩ patch e j) := by
  let f := fun p : ι × ι => if (patch e p.1 ∩ patch e p.2).Nonempty then
    μ.real (patch e p.1 ∩ patch e p.2) else 1
  have hp (p : ι × ι) : 0 < f p := by
    unfold f
    split
    next h' =>
      apply h.full _ ((patch_open _ _).inter (patch_open _ _)) h'
      rw [h.cover]
      exact inter_subset_left.trans (subset_iUnion _ _)
    exact zero_lt_one
  obtain ⟨g,hg,hh⟩ := uniform_pos _ hp
  exact ⟨g,hg,fun i j hij => by simpa [f,hij] using hh (i,j)⟩

#print axioms adjacent
#print axioms Windows.overlap

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

omit [MetricSpace E] [BorelSpace E] [Nonempty ι] [IsProbabilityMeasure μ] in
theorem somewhere_large (h : ∀ᵐ x ∂μ, x ∈ ⋃ i, U i) {m : ℝ}
    (hs : (Fintype.card ι:ℝ) * m < μ.real S) :
    ∃ i, m < μ.real (S ∩ U i) := by
  by_contra! he
  have hh : S =ᵐ[μ] ⋃ i, S ∩ U i := by
    filter_upwards [h] with x hx
    rw [← inter_iUnion,mem_inter_iff,and_iff_left hx]
  rw [measureReal_congr hh] at hs
  exact hs.not_ge ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp)))

omit [MetricSpace E] [BorelSpace E] in
theorem overlap_le (μ : Measure E) [IsProbabilityMeasure μ] (S V A B : Set E) :
    μ.real (A ∩ B) ≤ μ.real (S ∩ A) + μ.real (Vᶜ ∩ B) + μ.real (V \ S) := by
  have h : A ∩ B ⊆ (S ∩ A) ∪ (Vᶜ ∩ B) ∪ (V \ S) := by
    intro x hx
    by_cases h1 : x ∈ S
    · exact .inl (.inl ⟨h1,hx.1⟩)
    by_cases h2 : x ∈ V
    · exact .inr ⟨h2,h1⟩
    exact .inl (.inr ⟨h2,hx.2⟩)
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))

#print axioms somewhere_large
#print axioms overlap_le

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

omit [MetricSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem touches (h : ∀ᵐ x ∂μ, x ∈ D)
    (hp : 0 < μ.real S) : (S ∩ D).Nonempty := by
  have hh : S =ᵐ[μ] S ∩ D := by filter_upwards [h] with x hx; simp [hx]
  rw [measureReal_congr hh] at hp
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at hp
  simp at hp

omit [BorelSpace E] [IsProbabilityMeasure μ] in
theorem short_gap (h : ∀ᵐ x ∂μ, x ∈ D) (hd : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ L)
    (hs : thickens S V r) (hp : 0 < min (μ.real S) (μ.real Vᶜ)) :
    r < L := by
  obtain ⟨x,hx,hx'⟩ := touches h (lt_min_iff.mp hp).1
  obtain ⟨y,hy,hy'⟩ := touches h (lt_min_iff.mp hp).2
  exact lt_of_not_ge fun h' => hy (hs _ hx _ ((hd _ hy' _ hx').trans h'))

omit [BorelSpace E] [MeasurableSpace E] in
theorem thickens.shrink (h : thickens S V L) (hl : K ≤ L) : thickens S V K :=
  fun x hx y hy => h x hx y (hy.trans hl)

#print axioms touches
#print axioms short_gap
#print axioms thickens.shrink

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

omit [BorelSpace E] [Nonempty ι] in
theorem Windows.straddle (h : Windows μ D e a b L)
    (hc : IsPreconnected D) {t : ℝ}
    (h1 : (Fintype.card ι:ℝ) * t < μ.real S)
    (h2 : (Fintype.card ι:ℝ) * t < μ.real Vᶜ)
    (h3 : ∀ i, min (μ.real (S ∩ patch e i)) (μ.real (Vᶜ ∩ patch e i)) ≤ t) :
    ∃ i j, (patch e i ∩ patch e j).Nonempty ∧
      μ.real (patch e i ∩ patch e j) ≤ 2*t + μ.real (V \ S) := by
  have hf := h.fixed
  rw [h.cover] at hf
  have hn (i : ι) : (patch e i).Nonempty :=
    ⟨_,(fun _ => (1/2:ℝ)),in_core.mpr (fun _ => by norm_num),rfl⟩
  let p := fun i => t < μ.real (S ∩ patch e i)
  have hp : ∃ i, p i := somewhere_large hf h1
  have hq : ∃ i, ¬ p i := by
    obtain ⟨i,hi⟩ := somewhere_large hf h2
    exact ⟨i,fun hi' => (lt_min hi' hi).not_ge (h3 i)⟩
  obtain ⟨i,j,hi,hj,hij⟩ := adjacent hc h.cover (patch_open e) hn p hp hq
  have hu := le_of_not_gt hj
  have hl : μ.real (Vᶜ ∩ patch e i) ≤ t := le_of_not_gt
    (fun hh => (lt_min hi hh).not_ge (h3 i))
  refine ⟨i,j,hij,?_⟩
  rw [inter_comm]
  exact (overlap_le _ _ _ _ _).trans (by linarith)

#print axioms Windows.straddle

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem Windows.glue (h : Windows μ D e a b L) (hc : IsPreconnected D)
    {M t : ℝ} (hm : 0 < M) (hd : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ M)
    (ht : 0 < t) (hn : (Fintype.card ι:ℝ)*t < 1)
    (ho : ∀ i j, (patch e i ∩ patch e j).Nonempty →
      4*t ≤ μ.real (patch e i ∩ patch e j))
    (hK : max (2*M/t) (conductor b a L d/t) ≤ K) :
    passage μ (fun _ => 1) K := by
  intro r hrr S V hS hV _ hs
  simp only [share,setIntegral_const,smul_eq_mul,mul_one]
  have hr := hrr.1
  let m := min (μ.real S) (μ.real Vᶜ)
  have hm1 : m ≤ 1 := (min_le_left _ _).trans measureReal_le_one
  by_contra! hh
  have ht' : 0 < 4*r*m := measureReal_nonneg.trans_lt hh
  have hr' : 0 < r := hr.lt_of_ne fun he => by simp [← he] at ht'
  have hp : 0 < m := pos_of_mul_pos_right ht' (by positivity)
  have h0 : K * r < M := short_gap h.fixed hd hs hp
  have h1 : (2*M/t)*r < M :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hK) hr).trans_lt h0
  have h2 : 2*r < t := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ ht] at h1
    exact lt_of_mul_lt_mul_left (a:=M) (by linarith) hm.le
  have hgap : μ.real (V \ S) < 2*t := by
    have hq : 4*r*m ≤ 4*r*1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
    change _ < 4*r*m at hh
    linarith
  have hsmall (i : ι) : min (μ.real (S ∩ patch e i)) (μ.real (Vᶜ ∩ patch e i)) ≤ t*m := by
    have hl : conductor b a L d*(r/t) ≤ K*r := by
      rw [← mul_div_assoc,← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hK) hr
    have hq := (h.window_cross i (div_nonneg hr ht.le) hS hV
      (hs.shrink hl)).trans (measureReal_mono inter_subset_left)
    apply le_of_mul_le_mul_left _ (show 0 < 4*(r/t) by positivity)
    rw [show 4*(r/t)*(t*m) = 4*r*m by field_simp]
    exact hq.trans hh.le
  have hf : (Fintype.card ι:ℝ) * (t*m) < m := by
    rw [← mul_assoc]; exact mul_lt_of_lt_one_left hp hn
  obtain ⟨i,j,hij,hu⟩ := h.straddle hc (hf.trans_le (min_le_left _ _))
    (hf.trans_le (min_le_right _ _)) hsmall
  linarith [ho i j hij,mul_le_of_le_one_right ht.le hm1]

#print axioms Windows.glue

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem Windows.cell_size (h : Windows μ D e a b L) (i : ι) (q : Address d k) :
    (Fintype.card ι:ℝ)⁻¹ * a * mesh k^d ≤ ∫ x, weight e i q x ∂μ := by
  have hv := (h.subdivision i q univ MeasurableSet.univ).1
  simpa [share,tile,volume_block _ (mesh_pos k).le] using hv

omit [Nonempty ι] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem Windows.cell_diam (h : Windows μ D e a b L) (i : ι) (q : Address d k)
    (x y : E) (hx : 0 < weight e i q x) (hy : 0 < weight e i q y) :
    dist x y ≤ L * mesh k := by
  have hm (z : E) (hz : 0 < weight e i q z) : (e i).symm z ∈ tile q := by
    by_contra hh
    simp [weight,hh] at hz
  have hb := block_distance (corner q) (mesh_pos k).le _ (hm x hx) _ (hm y hy)
  simpa using (h.speed i _ _).trans (mul_le_mul_of_nonneg_left hb h.bound.le)

theorem Windows.cell_passage (h : Windows μ D e a b L)
    (i : ι) (q : Address d k)
    (hK : conductor b ((Fintype.card ι:ℝ)⁻¹*a) L d ≤ K) :
    passage μ (weight e i q) (K*mesh k) := by
  intro r hr S V hS hV _ hs
  have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (h.subdivision i q).cross (mul_pos (by positivity) h.lower) h.upper
    h.bound (mesh_pos k) (convex_block _ _) (block_distance _ (mesh_pos k).le)
    (measurable_block _ _) (block_finite _ _) (fun _ _ _ _ => h.speed i _ _)
    (e i).measurable hr.1 hS hV
  apply thickens.shrink hs
  simp only [Grid,Module.finrank_pi,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (mesh_pos k).le) hr.1

#print axioms Windows.cell_size
#print axioms Windows.cell_diam
#print axioms Windows.cell_passage

end NonLocalLib.Kernel.MassAssignment
