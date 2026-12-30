module

public import NonLocalLib.Kernel.MatchSections
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grids inside bi-Lipschitz coordinate patches
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {d k : ℕ}

abbrev Grid (d : ℕ) := Fin d → ℝ

def block (u : Grid d) (s : ℝ) : Set (Grid d) :=
  univ.pi (fun i => Ico (u i) (u i + s))

def core (d : ℕ) : Set (Grid d) :=
  univ.pi (fun _ => Ioo (0:ℝ) 1)

variable {u x : Grid d} {s : ℝ}

theorem mem_block : x ∈ block u s ↔ ∀ i, u i ≤ x i ∧ x i < u i + s := by
  simp [block,Set.mem_pi]

theorem measurable_block (u : Grid d) (s : ℝ) : MeasurableSet (block u s) :=
  MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ico)

theorem convex_block (u : Grid d) (s : ℝ) : Convex ℝ (block u s) :=
  convex_pi fun _ _ => convex_Ico _ _

theorem volume_block (u : Grid d) (hs : 0 ≤ s) :
    volume.real (block u s) = s^d := by
  rw [Measure.real,block,Real.volume_pi_Ico_toReal (a:=u) (b:=fun i => u i+s)
    (fun _ => le_add_of_nonneg_right hs)]
  simp

theorem block_finite (u : Grid d) (s : ℝ) : volume (block u s) ≠ ∞ := by
  rw [block,Real.volume_pi_Ico (a:=u) (b:=fun i => u i+s)]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem block_distance (u : Grid d) (hs : 0 ≤ s) :
    ∀ x ∈ block u s, ∀ y ∈ block u s, dist x y ≤ s := by
  intro x hx y hy
  rw [dist_pi_le_iff hs]
  intro i
  rw [Real.dist_eq,abs_le]
  obtain ⟨hl,hu⟩ := mem_block.mp hx i
  obtain ⟨hl',hu'⟩ := mem_block.mp hy i
  constructor <;> linarith

theorem in_core : x ∈ core d ↔ ∀ i, 0 < x i ∧ x i < 1 := by
  simp [core,Set.mem_pi]

theorem core_open (d : ℕ) : IsOpen (core d) :=
  isOpen_set_pi (finite_univ) (fun _ _ => isOpen_Ioo)

theorem core_sub (d : ℕ) : core d ⊆ block 0 1 := by
  intro x hx
  exact mem_block.mpr fun i => by
    obtain ⟨h,h'⟩ := in_core.mp hx i
    simpa using And.intro h.le h'

theorem core_faces (d : ℕ) : volume (block (0:Grid d) 1 \ core d) = 0 := by
  have h : volume (core d) = 1 := by
    rw [core,Real.volume_pi_Ioo (a:=fun _ : Fin d => 0) (b:=fun _ => 1)]
    simp
  rw [measure_sdiff (core_sub d) (core_open d).measurableSet.nullMeasurableSet (by simp [h]),
    h,block,Real.volume_pi_Ico (a:=0) (b:=fun i => (0:Grid d) i+1)]
  simp

#print axioms mem_block
#print axioms measurable_block
#print axioms convex_block
#print axioms volume_block
#print axioms block_finite
#print axioms block_distance
#print axioms in_core
#print axioms core_open
#print axioms core_sub
#print axioms core_faces

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {d k : ℕ}

abbrev Bits (d : ℕ) := Fin d → Bool

def Address (d : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Address d n × Bits d

instance addressFinite (d : ℕ) : ∀ k, Fintype (Address d k)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI : Fintype (Address d n) := addressFinite d n
    inferInstanceAs (Fintype (Address d n × Bits d))

def elder (a : Address d (k+1)) : Address d k :=
  (show Address d k × Bits d from a).1

def nextCorner (u : Grid d) (s : ℝ) (b : Bits d) : Grid d :=
  fun i => if b i then u i + s / 2 else u i

def corner {d : ℕ} : ∀ {k}, Address d k → Grid d
  | 0,_ => 0
  | n+1,a =>
    let z : Address d n × Bits d := a
    nextCorner (corner z.1) (mesh n) z.2

def tile (a : Address d k) := block (corner a) (mesh k)

def son (a : Address d k) (b : Bits d) : Address d (k+1) := (a,b)

theorem tile_root (a : Address d 0) : tile a = block 0 1 := by
  rw [tile,corner,mesh,pow_zero]

theorem tile_next (a : Address d k) (b : Bits d) :
    tile (son a b) = block (nextCorner (corner a) (mesh k) b) (mesh k/2) := by
  rw [tile,mesh_succ]; rfl

theorem tile_mono (a : Address d k) (b : Bits d) : tile (son a b) ⊆ tile a := by
  intro x hx
  rw [tile_next,mem_block] at hx
  refine mem_block.mpr fun i => ?_
  specialize hx i
  have ht := mesh_pos k
  unfold nextCorner at hx
  split at hx <;> constructor <;> linarith [hx.1,hx.2]

theorem tile_sub (a : Address d k) : tile a ⊆ block 0 1 := by
  induction k with
  | zero => rw [tile_root]
  | succ k ih =>
    let z : Address d k × Bits d := a
    exact (tile_mono z.1 z.2).trans (ih z.1)

#print axioms tile_root
#print axioms tile_next
#print axioms tile_mono
#print axioms tile_sub

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {d k : ℕ}

def chooseBit (a : Address d k) (x : Grid d) : Bits d :=
  fun i => decide ((corner a) i + mesh k/2 ≤ x i)

theorem in_son (a : Address d k) (x : Grid d) (b : Bits d) :
    x ∈ tile (son a b) ↔ x ∈ tile a ∧ b = chooseBit a x := by
  constructor
  · intro hx
    refine ⟨tile_mono a b hx,?_⟩
    rw [tile_next,mem_block] at hx
    funext i
    specialize hx i
    unfold nextCorner at hx
    unfold chooseBit
    cases e : b i
    · simp [e] at hx
      simp [not_le.mpr hx.2]
    · simp [e] at hx
      simp [hx.1]
  rintro ⟨hx,rfl⟩
  rw [tile_next,mem_block]
  intro i
  obtain ⟨hl,hu⟩ := mem_block.mp hx i
  by_cases h : corner a i + mesh k/2 ≤ x i
  · simp [nextCorner,chooseBit,h]
    linarith
  · simp [nextCorner,chooseBit,h,hl,lt_of_not_ge h]

theorem sons_mass (a : Address d k) (x : Grid d) (w : ℝ) :
    (∑ b : Bits d, if x ∈ tile (son a b) then w else 0) =
      if x ∈ tile a then w else 0 := by
  by_cases hx : x ∈ tile a <;> simp [in_son,hx]

theorem descend_mass (a : Address d k) (x : Grid d) (w : ℝ) :
    (∑ q : Address d (k+1) with elder q = a, if x ∈ tile q then w else 0) =
      if x ∈ tile a then w else 0 := by
  rw [Finset.sum_filter]
  change (∑ q : Address d k × Bits d, if q.1 = a then
    (if x ∈ tile (son q.1 q.2) then w else 0) else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [← Finset.ite_sum_zero]
  simp [sons_mass]

#print axioms in_son
#print axioms sons_mass
#print axioms descend_mass

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] {f : E → F} {L : ℝ≥0}

theorem image_control (ν : Measure E) [ν.IsAddHaarMeasure]
    (τ : Measure F) [τ.IsAddHaarMeasure]
    (he : Module.finrank ℝ E = Module.finrank ℝ F)
    (hf : LipschitzWith L f) :
    ∃ C > (0:ℝ), ∀ U : Set E, ν U ≠ ∞ →
      τ (f '' U) ≠ ∞ ∧ τ.real (f '' U) ≤ C * ν.real U := by
  let a := Measure.hausdorffMeasure (X:=E) (Module.finrank ℝ E)
  let b := Measure.hausdorffMeasure (X:=F) (Module.finrank ℝ F)
  let c := τ.addHaarScalarFactor b
  let s := a.addHaarScalarFactor ν
  have ha (U : Set E) : a U = (s:ℝ≥0∞) * ν U := by
    have hh : a = s • ν := Measure.isAddLeftInvariant_eq_smul a ν
    exact congrArg (fun m : Measure E => m U) hh
  have hb (V : Set F) : τ V = (c:ℝ≥0∞) * b V := by
    have hh : τ = c • b := Measure.isAddLeftInvariant_eq_smul τ b
    exact congrArg (fun m : Measure F => m V) hh
  let k := c * L ^ Module.finrank ℝ E * s
  refine ⟨(k:ℝ)+1,by positivity,fun U hU => ?_⟩
  have hh : b (f '' U) ≤ (L:ℝ≥0∞) ^ Module.finrank ℝ E * a U := by
    have hi := hf.hausdorffMeasure_image_le
      (show 0 ≤ (Module.finrank ℝ E : ℝ) by positivity) U
    rw [ENNReal.rpow_natCast] at hi
    unfold b
    rw [← he]
    exact hi
  have hm : τ (f '' U) ≤ (k:ℝ≥0∞) * ν U := by
    rw [hb]
    refine (mul_le_mul_right hh _).trans_eq ?_
    rw [ha]
    unfold k
    simp [mul_assoc]
  have ht := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r:=k)) hU
  refine ⟨ne_top_of_le_ne_top ht hm,?_⟩
  have ht' := ENNReal.toReal_mono ht hm
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at ht'
  exact ht'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ENNReal.toReal_nonneg)

#print axioms image_control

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

def patch (e : ι → Grid d ≃ₜ E) (i : ι) : Set E := e i '' core d

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nonempty ι] in
theorem patch_open (e : ι → Grid d ≃ₜ E) (i : ι) : IsOpen (patch e i) :=
  (e i).isOpenMap _ (core_open d)

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nonempty ι] in
theorem in_patch {x : E} : x ∈ patch e i ↔ (e i).symm x ∈ core d := by
  rw [patch,← Homeomorph.preimage_symm]
  rfl

structure Windows (μ : Measure E) (D : Set E) {ι : Type*}
    (e : ι → Grid d ≃ₜ E) (a b L : ℝ) : Prop where
  lower : 0 < a
  upper : 0 < b
  bound : 0 < L
  cover : D = ⋃ i, patch e i
  fixed : ∀ᵐ x ∂μ, x ∈ D
  full : ∀ U : Set E, IsOpen U → U.Nonempty → U ⊆ D → 0 < μ.real U
  speed : ∀ i x y, dist (e i x) (e i y) ≤ L * dist x y
  volume_control : ∀ i T, MeasurableSet T → T ⊆ core d →
    a * volume.real T ≤ μ.real (e i '' T) ∧ μ.real (e i '' T) ≤ b * volume.real T

omit [MeasurableSpace E] [MetricSpace E] [BorelSpace E] in
theorem uniform_pos (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m > (0:ℝ), ∀ i, m ≤ f i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i,hf i,fun j => hi j (Finset.mem_univ j)⟩

omit [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [Nonempty ι] in
theorem uniform_ceiling (f : ι → ℝ) :
    ∃ M > (0:ℝ), ∀ i, f i ≤ M := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range f
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _),
    fun i => (hC (mem_range_self i)).trans (le_max_right _ _)⟩

#print axioms patch_open
#print axioms in_patch
#print axioms uniform_pos
#print axioms uniform_ceiling

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [ν.IsAddHaarMeasure]
    {D S V : Set E} {d k : ℕ} {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

/-- Two-sided bounds on measurable subsets of D, e.g. from an a.e.
bounded density separated from zero. -/
def densityBounds (μ ν : Measure E) (D : Set E) (a b : ℝ) : Prop :=
  ∀ S, MeasurableSet S → S ⊆ D →
    a * ν.real S ≤ μ.real S ∧ μ.real S ≤ b * ν.real S

theorem box_control (hd : Module.finrank ℝ E = d) (e : Grid d ≃ₜ E)
    {R S : ℝ≥0} (h1 : LipschitzWith R e) (h2 : LipschitzWith S e.symm)
    (hD : e '' core d ⊆ D) (h : densityBounds μ ν D a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ l > (0:ℝ), ∃ u > (0:ℝ), ∀ T : Set (Grid d), MeasurableSet T → T ⊆ core d →
      l * volume.real T ≤ μ.real (e '' T) ∧ μ.real (e '' T) ≤ u * volume.real T := by
  have he : Module.finrank ℝ (Grid d) = Module.finrank ℝ E := by simp [hd,Grid]
  obtain ⟨C,hC,hc⟩ := image_control volume ν he h1
  obtain ⟨M,hM,hm⟩ := image_control ν volume he.symm h2
  refine ⟨a / M,div_pos ha hM,b*C,mul_pos hb hC,fun T ht hT => ?_⟩
  have hf := measure_ne_top_of_subset (hT.trans (core_sub d)) (block_finite _ _)
  obtain ⟨hf',hu⟩ := hc T hf
  have hinv : e.symm '' (e '' T) = T := by rw [← e.symm.preimage_symm];simp
  have hl := (hm _ hf').2
  rw [hinv] at hl
  have hh := h _ (e.measurableEmbedding.measurableSet_image.mpr ht)
    ((image_mono hT).trans hD)
  constructor
  · refine le_trans ?_ hh.1
    rw [div_mul_eq_mul_div,div_le_iff₀ hM]
    exact (mul_le_mul_of_nonneg_left hl ha.le).trans_eq (by ring)
  exact hh.2.trans ((mul_le_mul_of_nonneg_left hu hb.le).trans_eq (mul_assoc _ _ _).symm)

#print axioms box_control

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

theorem core_real {T : Set (Grid d)} (hQ : T ⊆ block (0:Grid d) 1) :
    volume.real (T ∩ core d) = volume.real T := by
  have hg : volume (T \ core d) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hQ) (core_faces d)
  rw [← Set.sdiff_sdiff_right_self (s:=T) (t:=core d)]
  exact congrArg ENNReal.toReal (measure_sdiff_null hg)

omit [Nonempty ι] [Fintype ι] [IsProbabilityMeasure μ] in
theorem Windows.cell_volume (h : Windows μ D e a b L)
    (i : ι) {T : Set (Grid d)} (hm : MeasurableSet T) (ht : T ⊆ block 0 1)
    (hs : MeasurableSet S) :
    a * volume.real (T ∩ e i ⁻¹' S) ≤
        μ.real (S ∩ (e i).symm ⁻¹' T ∩ patch e i) ∧
    μ.real (S ∩ (e i).symm ⁻¹' T ∩ patch e i) ≤ b * volume.real (T ∩ e i ⁻¹' S) := by
  have hv := h.volume_control i _ ((hm.inter ((e i).measurable hs)).inter
    (core_open d).measurableSet) inter_subset_right
  rw [core_real (inter_subset_left.trans ht)] at hv
  have he : (e i) '' ((T ∩ e i ⁻¹' S) ∩ core d) = S ∩ (e i).symm ⁻¹' T ∩ patch e i := by
    rw [← (e i).preimage_symm]
    ext x
    simp [in_patch,and_comm]
  rw [he] at hv
  exact hv

#print axioms core_real
#print axioms Windows.cell_volume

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

def multiplicity (U : ι → Set E) (x : E) : ℝ :=
  ∑ i, (U i).indicator (fun _ => (1:ℝ)) x

def portion (U : ι → Set E) (i : ι) : E → ℝ :=
  (U i).indicator (fun x => (multiplicity U x)⁻¹)

omit [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [Nonempty ι] in
theorem multiplicity_bounds {x : E} (h : x ∈ U i) :
    1 ≤ multiplicity U x ∧ multiplicity U x ≤ Fintype.card ι := by
  unfold multiplicity
  constructor
  · have hs := Finset.single_le_sum
      (f:=fun j => (U j).indicator (fun _ => (1:ℝ)) x)
      (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) x) (Finset.mem_univ i)
    simpa [h] using hs
  have hs (j : ι) : (U j).indicator (fun _ => (1:ℝ)) x ≤ 1 := by
    by_cases hj : x ∈ U j <;> simp [hj]
  exact (Finset.sum_le_sum (fun j _ => hs j)).trans_eq (by simp)

omit [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [Nonempty ι] in
theorem portion_bounds {x : E} (h : x ∈ U i) :
    (Fintype.card ι:ℝ)⁻¹ ≤ portion U i x ∧ portion U i x ≤ 1 := by
  obtain ⟨h1,h2⟩ := multiplicity_bounds h
  rw [portion,indicator_of_mem h]
  exact ⟨by simpa [one_div] using one_div_le_one_div_of_le (zero_lt_one.trans_le h1) h2,inv_le_one_of_one_le₀ h1⟩

omit [MetricSpace E] [BorelSpace E] [Nonempty ι] in
theorem portion_part (hm : ∀ j, MeasurableSet (U j)) (i : ι) : Part (portion U i) := by
  constructor
  · exact (Measurable.inv (Finset.measurable_fun_sum _ (fun j _ =>
      measurable_const.indicator (hm j)))).indicator (hm i)
  · intro x
    by_cases hx : x ∈ U i
    · exact (show 0 ≤ (Fintype.card ι:ℝ)⁻¹ by positivity).trans (portion_bounds hx).1
    · simp [portion,hx]
  intro x
  by_cases hx : x ∈ U i
  · exact (portion_bounds hx).2
  · simp [portion,hx]

omit [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [Nonempty ι] in
theorem portion_total {x : E} (h : x ∈ ⋃ i, U i) :
    ∑ i, portion U i x = 1 := by
  have hs (i : ι) : portion U i x =
      (U i).indicator (fun _ => (1:ℝ)) x * (multiplicity U x)⁻¹ := by
    by_cases hx : x ∈ U i <;> simp [portion,hx]
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  simp_rw [hs]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (zero_lt_one.trans_le (multiplicity_bounds hj).1).ne'

#print axioms multiplicity_bounds
#print axioms portion_bounds
#print axioms portion_part
#print axioms portion_total

end NonLocalLib.Kernel.MassAssignment
