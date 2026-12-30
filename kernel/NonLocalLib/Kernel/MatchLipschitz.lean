module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.WithDensity
public import NonLocalLib.Kernel.MatchPyramid
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# One-sided boundary charts and density bounds

A local one-sided graph in linear coordinates yields a finite cover
with controlled volume distortion. A reciprocal overlap weight
assigns unit total mass at every point in the domain.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [ν.IsAddHaarMeasure]
    {D S V : Set E} {d k : ℕ} {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

def twoWay {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X ≃ₜ Y) : Prop :=
  (∃ K, LipschitzWith K f) ∧ (∃ L, LipschitzWith L f.symm)

theorem twoWay.chain {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {f : X ≃ₜ Y} {g : Y ≃ₜ Z} (hf : twoWay f) (hg : twoWay g) : twoWay (f.trans g) := by
  obtain ⟨⟨_,hp⟩,⟨_,hp'⟩⟩ := hf
  obtain ⟨⟨_,hq⟩,⟨_,hq'⟩⟩ := hg
  exact ⟨⟨_,hq.comp hp⟩,⟨_,hp'.comp hq'⟩⟩

theorem uniform_boxes (hd : Module.finrank ℝ E = d) (hcover : D = ⋃ i, patch e i)
    (hLip : ∀ i, twoWay (e i)) (h : densityBounds μ ν D a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ l > (0:ℝ), ∃ u > (0:ℝ), ∀ i T, MeasurableSet T → T ⊆ core d →
      l * volume.real T ≤ μ.real (e i '' T) ∧ μ.real (e i '' T) ≤ u * volume.real T := by
  have hi (i : ι) : patch e i ⊆ D := by rw [hcover];exact subset_iUnion _ _
  have hq (i : ι) := box_control hd (e i) (hLip i).1.choose_spec (hLip i).2.choose_spec
    (hi i) h ha hb
  choose l hl u _ hq' using hq
  obtain ⟨c,hc,hc'⟩ := uniform_pos l hl
  obtain ⟨C,hC,hC'⟩ := uniform_ceiling u
  refine ⟨c,hc,C,hC,fun i T ht hT => ?_⟩
  obtain ⟨hp,hu⟩ := hq' i T ht hT
  exact ⟨(mul_le_mul_of_nonneg_right (hc' i) measureReal_nonneg).trans hp,
    hu.trans (mul_le_mul_of_nonneg_right (hC' i) measureReal_nonneg)⟩

theorem charts_windows (hd : Module.finrank ℝ E = d) (hcover : D = ⋃ i, patch e i)
    (hLip : ∀ i, twoWay (e i)) (h : densityBounds μ ν D a b) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ᵐ x ∂μ, x ∈ D) (hM : Bornology.IsBounded D) :
    ∃ l u L, Windows μ D e l u L := by
  obtain ⟨l,hl,u,hu,hq⟩ := uniform_boxes hd hcover hLip h ha hb
  let f := fun i => ((hLip i).1.choose : ℝ)
  obtain ⟨L,hL,hL'⟩ := uniform_ceiling f
  refine ⟨l,u,L,hl,hu,hL,hcover,hf,?_,?_,hq⟩
  · intro U hU hn hsub
    have hp := ENNReal.toReal_pos (hU.measure_pos ν hn).ne'
      ((hM.subset hsub).measure_lt_top.ne)
    exact (mul_pos ha hp).trans_le (h U hU.measurableSet hsub).1
  intro i x y
  exact ((hLip i).1.choose_spec.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (hL' i) dist_nonneg)

#print axioms twoWay.chain
#print axioms uniform_boxes
#print axioms charts_windows

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {d k : ℕ}

def horizontal (j : Fin d) (x : Grid d) : Grid d := fun i => if i = j then 0 else x i

def liftHeight (j : Fin d) (g : Grid d → ℝ) (x : Grid d) : Grid d :=
  fun i => if i = j then g (horizontal j x) else 0

theorem horizontal_lip (j : Fin d) : LipschitzWith 1 (horizontal j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  have hl := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist x y))
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  by_cases h : i = j
  · simp [horizontal,h,dist_nonneg]
  simpa [horizontal,h] using hl i

theorem height_lip (j : Fin d) {g : Grid d → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) :
    LipschitzWith M (liftHeight j g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := hg.comp (horizontal_lip j)
  rw [mul_one] at hh
  have h0 := mul_nonneg M.coe_nonneg (dist_nonneg (x:=x) (y:=y))
  rw [dist_pi_le_iff h0]
  intro i
  by_cases h : i = j
  · simpa [liftHeight,h] using hh.dist_le_mul x y
  · simpa [liftHeight,h] using h0

theorem horizontal_shear (j : Fin d) (g : Grid d → ℝ) (x : Grid d) :
    horizontal j (x + liftHeight j g x) = horizontal j x ∧
    horizontal j (x - liftHeight j g x) = horizontal j x := by
  constructor <;> funext i <;> by_cases hi : i = j <;> simp [horizontal,liftHeight,hi]

def shear (j : Fin d) {g : Grid d → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) :
    Grid d ≃ₜ Grid d where
  toFun x := x + liftHeight j g x
  invFun x := x - liftHeight j g x
  left_inv x := by
    have h : liftHeight j g (x + liftHeight j g x) = liftHeight j g x := by
      exact congrArg (fun z i => if i = j then g z else 0) (horizontal_shear j g x).1
    change x + liftHeight j g x - liftHeight j g (x + liftHeight j g x) = _
    rw [h,add_sub_cancel_right]
  right_inv x := by
    have h : liftHeight j g (x - liftHeight j g x) = liftHeight j g x := by
      exact congrArg (fun z i => if i = j then g z else 0) (horizontal_shear j g x).2
    change x - liftHeight j g x + liftHeight j g (x - liftHeight j g x) = _
    rw [h,sub_add_cancel]
  continuous_toFun := (LipschitzWith.id.add (height_lip j hg)).continuous
  continuous_invFun := (LipschitzWith.id.sub (height_lip j hg)).continuous

theorem shear_bilip (j : Fin d) {g : Grid d → ℝ} {M : ℝ≥0}
    (hg : LipschitzWith M g) : twoWay (shear j hg) :=
  ⟨⟨_,LipschitzWith.id.add (height_lip j hg)⟩,⟨_,LipschitzWith.id.sub (height_lip j hg)⟩⟩

#print axioms horizontal_lip
#print axioms height_lip
#print axioms horizontal_shear
#print axioms shear_bilip

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {d k : ℕ}

variable {r : ℝ} {I : Set (Fin d)}

def originInBox (I : Set (Fin d)) : Grid d := fun i => if i ∈ I then 0 else 1/2

def shiftBox (I : Set (Fin d)) (hr : 0 < r) : Grid d ≃ₜ Grid d :=
  (Homeomorph.addRight (-originInBox I)).trans (Homeomorph.smulOfNeZero r hr.ne')

theorem shift_apply (hr : 0 < r) (x : Grid d) (i : Fin d) :
    shiftBox I hr x i = r * (x i - originInBox I i) := by
  rw [sub_eq_add_neg];rfl

theorem shift_bilip (I : Set (Fin d)) (hr : 0 < r) : twoWay (shiftBox I hr) := by
  constructor
  · refine ⟨⟨r,hr.le⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (r • (x + -originInBox I)) (r • (y + -originInBox I)) ≤ r * dist x y
    rw [dist_eq_norm_sub,← smul_sub,add_sub_add_right_eq_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,dist_eq_norm_sub]
  · refine ⟨⟨r⁻¹,(inv_pos.mpr hr).le⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (r⁻¹ • x - -originInBox I) (r⁻¹ • y - -originInBox I) ≤ r⁻¹ * dist x y
    rw [dist_eq_norm_sub,sub_sub_sub_cancel_right,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),dist_eq_norm_sub]

theorem shift_in (I : Set (Fin d)) (hr : 0 < r) (x : Grid d) (hx : x ∈ core d) :
    dist (shiftBox I hr x) 0 < r ∧ ∀ i ∈ I, 0 < shiftBox I hr x i := by
  constructor
  · rw [dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq,Pi.zero_apply,sub_zero,shift_apply,abs_mul,abs_of_pos hr]
    apply mul_lt_of_lt_one_right hr
    obtain ⟨hl,hu⟩ := in_core.mp hx i
    unfold originInBox
    split <;> rw [abs_lt] <;> constructor <;> linarith
  intro i hi
  simp only [shift_apply,originInBox,hi,ite_true,sub_zero]
  exact mul_pos hr (in_core.mp hx i).1

theorem shift_near (I : Set (Fin d)) (hr : 0 < r) (x : Grid d)
    (hx : dist x 0 < r/2) (hi : ∀ i ∈ I, 0 < x i) :
    x ∈ shiftBox I hr '' core d := by
  refine ⟨fun i => x i/r + originInBox I i, in_core.mpr (fun i => ?_),?_⟩
  · have h := (dist_pi_lt_iff (half_pos hr)).mp hx i
    rw [Real.dist_eq,Pi.zero_apply,sub_zero,abs_lt] at h
    have hu : x i/r < 1/2 := (div_lt_iff₀ hr).mpr (by linarith [h.2])
    have hl : -(1/2) < x i/r := (lt_div_iff₀ hr).mpr (by linarith [h.1])
    unfold originInBox
    by_cases h' : i ∈ I
    · simp [h',div_pos (hi i h') hr];linarith
    · simp [h'];constructor <;> linarith
  funext i
  rw [shift_apply,add_sub_cancel_right,mul_div_cancel₀ _ hr.ne']

#print axioms shift_apply
#print axioms shift_bilip
#print axioms shift_in
#print axioms shift_near

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {d : ℕ} {x : E}

/-- Local one-sided Lipschitz graph in linear coordinates centered at
each boundary point. The graph function is evaluated on the hyperplane
where coordinate j has been deleted and filled with zero. -/
def graphBoundary (D : Set E) (d : ℕ) :=
  ∀ x ∈ frontier D, ∃ (A : Grid d ≃L[ℝ] E) (j : Fin d) (g : Grid d → ℝ)
    (W : Set (Grid d)) (K : ℝ≥0), W ∈ 𝓝 (0:Grid d) ∧ LipschitzOnWith K g W ∧ g 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0:Grid d), x + A z ∈ D ↔ g (horizontal j z) < z j

def flatAt (D : Set E) (d : ℕ) (x : E) :=
  ∃ (e : Grid d ≃ₜ E) (I : Set (Fin d)), twoWay e ∧ e 0 = x ∧
    ∀ᶠ z in 𝓝 (0:Grid d), e z ∈ D ↔ ∀ i ∈ I, 0 < z i

def centered (x : E) (A : Grid d ≃L[ℝ] E) :=
  A.toHomeomorph.trans (Homeomorph.addLeft x)

theorem centered_bilip (x : E) (A : Grid d ≃L[ℝ] E) : twoWay (centered x A) := by
  apply twoWay.chain
  · exact ⟨⟨_,A.toContinuousLinearMap.lipschitzWith⟩,⟨_,A.symm.toContinuousLinearMap.lipschitzWith⟩⟩
  exact ⟨⟨_,(LipschitzWith.const x).add LipschitzWith.id⟩,
    ⟨_,(LipschitzWith.const (-x)).add LipschitzWith.id⟩⟩

theorem graphBoundary.flatten (hD : graphBoundary D d) (hx : x ∈ frontier D) :
    flatAt D d x := by
  obtain ⟨A,j,g,W,K,hW,hg,h0,hg'⟩ := hD _ hx
  obtain ⟨f,hf,he⟩ := hg.extend_real
  have hz : horizontal j 0 = 0 := by ext; simp [horizontal]
  have hf0 : f 0 = 0 := (he (mem_of_mem_nhds hW)).symm.trans h0
  let u := shear j hf
  have hu : u 0 = 0 := by
    change 0 + liftHeight j f 0 = 0
    ext; simp [liftHeight,hz,hf0]
  refine ⟨u.trans (centered x A),{j},twoWay.chain (shear_bilip j hf) (centered_bilip x A),
    ?_,?_⟩
  · change x + A (u 0) = x
    rw [hu,map_zero,add_zero]
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [hu] using u.continuous.tendsto 0
  have hs : Tendsto (horizontal j) (𝓝 0) (𝓝 0) := by
    simpa only [hz] using (horizontal_lip j).continuous.tendsto 0
  filter_upwards [ht.eventually hg',hs.eventually hW] with z hq hw
  change x + A (u z) ∈ D ↔ _
  have ho : horizontal j (u z) = horizontal j z := (horizontal_shear j f z).1
  have hq' : u z j = z j + f (horizontal j z) := by
    change z j + liftHeight j f z j = _
    simp [liftHeight]
  rw [hq,ho,he hw,hq']
  simp

#print axioms centered_bilip
#print axioms graphBoundary.flatten

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {d : ℕ} {x : E}

omit [NormedSpace ℝ E] in
theorem flatAt.window (h : flatAt D d x) :
    ∃ (e : Grid d ≃ₜ E) (U : Set E), twoWay e ∧ IsOpen U ∧ x ∈ U ∧
      D ∩ U ⊆ e '' core d ∧ e '' core d ⊆ D := by
  obtain ⟨A,I,hA,h0,hf⟩ := h
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hf
  refine ⟨(shiftBox I hr).trans A,A '' ball 0 (r/2),(shift_bilip I hr).chain hA,
    A.isOpenMap _ isOpen_ball,⟨0,mem_ball_self (half_pos hr),h0⟩,?_,?_⟩
  · rintro _ ⟨hy,z,hz,rfl⟩
    have hp := (hh ((mem_ball.mp hz).trans (half_lt_self hr))).mp hy
    obtain ⟨v,hv,rfl⟩ := shift_near I hr z (mem_ball.mp hz) hp
    exact ⟨v,hv,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨he,hh'⟩ := shift_in I hr v hv
  exact (hh he).mpr hh'

theorem graphBoundary.at_closure [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = d) (h : graphBoundary D d)
    (hD : IsOpen D) (hx : x ∈ closure D) : flatAt D d x := by
  by_cases hi : x ∈ D
  · let A : Grid d ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [Grid,hd])
    have hz : centered x A 0 = x := by change x + A 0 = _; simp
    refine ⟨centered x A,∅,centered_bilip x A,hz,?_⟩
    have ht := (centered x A).continuous.tendsto 0
    filter_upwards [ht (hD.mem_nhds (by rwa [hz]))] with z hz'
    exact iff_of_true hz' (by simp)
  exact h.flatten (by rw [frontier,hD.interior_eq]; exact ⟨hx,hi⟩)

#print axioms flatAt.window
#print axioms graphBoundary.at_closure

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {d : ℕ} {x : E}

/-- The neighborhoods, rather than just their intersections with the
domain, cover its compact closure. The charts themselves stay in D. -/
theorem graphBoundary.finite_cover [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = d) (h : graphBoundary D d)
    (hD : IsOpen D) (hn : D.Nonempty) (hb : Bornology.IsBounded D) :
    ∃ (t : Finset (closure D)) (e : t → Grid d ≃ₜ E),
      Nonempty t ∧ D = ⋃ i, patch e i ∧ ∀ i, twoWay (e i) := by
  have loc (p : closure D) := (h.at_closure hd hD p.property).window
  choose c U hc hu hx hp hs using loc
  have hcov : closure D ⊆ ⋃ p, U p := by
    intro x hx'
    exact mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  obtain ⟨t,ht⟩ := hb.isCompact_closure.elim_finite_subcover U hu hcov
  obtain ⟨x,hx'⟩ := hn
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (ht (subset_closure hx'))
  refine ⟨t,fun j => c j.val,⟨⟨i,hi⟩⟩,?_,fun j => hc j.val⟩
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨j,hj,hjy⟩ := mem_iUnion₂.mp (ht (subset_closure hy))
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hp j ⟨hy,hjy⟩⟩
  exact iUnion_subset fun j => hs j.val

#print axioms graphBoundary.finite_cover

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν μ : Measure E} [ν.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {ρ : E → ℝ≥0∞} {D : Set E} {a b : ℝ}
    [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {Z : ℕ → X → E}

omit [BorelSpace E] in
theorem density_control (he : μ = ν.withDensity ρ) (hD : Bornology.IsBounded D)
    (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂ν, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    densityBounds μ ν D a b := by
  intro S hS hs
  have hf : ν S ≠ ∞ := (hD.subset hs).measure_lt_top.ne
  have hf' : μ S ≠ ∞ := measure_ne_top _ _
  have h0 : ∀ᵐ x ∂ν.restrict S, ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b := by
    filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem hS] with x hx hx'
    exact hx (hs hx')
  have hl : ENNReal.ofReal a * ν S ≤ μ S := by
    rw [he,withDensity_apply _ hS,← setLIntegral_const]
    exact lintegral_mono_ae (h0.mono fun _ hx => hx.1)
  have hu : μ S ≤ ENNReal.ofReal b * ν S := by
    rw [he,withDensity_apply _ hS,← setLIntegral_const]
    exact lintegral_mono_ae (h0.mono fun _ hx => hx.2)
  constructor
  · simpa [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le] using
      ENNReal.toReal_mono hf' hl
  simpa [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hu

#print axioms density_control

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν μ : Measure E} [ν.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {ρ : E → ℝ≥0∞} {D : Set E} {a b : ℝ}
    [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {Z : ℕ → X → E}

/-- Almost sure ball-union control on an open, bounded connected set
with locally Lipschitz boundary. The rate is sharp in dimensions three
and higher. In dimension two the dyadic sum costs a full logarithm
on top of the square-root sampling scale. -/
theorem Draws.region (hw : Draws P μ Z) (hd : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen D) (hc : IsConnected D) (hD : Bornology.IsBounded D)
    (hr : graphBoundary D (Module.finrank ℝ E)) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (he : μ = ν.withDensity ρ) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂ν, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P, ∀ᶠ n in atTop, enough μ
      (fun i : Fin n => Z i.val ω) (C * treeRate (Module.finrank ℝ E) n) := by
  obtain ⟨t,e,ht,hcov,hLip⟩ := hr.finite_cover rfl ho hc.nonempty hD
  obtain ⟨_,_,_,hs⟩ := charts_windows rfl hcov hLip (density_control he hD ha hb hh) ha hb hf hD
  obtain ⟨M,hm,hM⟩ := (Metric.isBounded_iff_exists_ge 1).mp hD
  obtain ⟨p,hp,K,hK,⟨s⟩⟩ := hs.hierarchy hc.isPreconnected
    (zero_lt_one.trans_le hm) (fun _ h _ h' => hM h h')
  exact s.random hd hp hK hw

theorem Draws.region_high (hw : Draws P μ Z) (hd : 3 ≤ Module.finrank ℝ E)
    (ho : IsOpen D) (hc : IsConnected D) (hD : Bornology.IsBounded D)
    (hr : graphBoundary D (Module.finrank ℝ E)) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (he : μ = ν.withDensity ρ) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂ν, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P, ∀ᶠ n in atTop, enough μ
      (fun i : Fin n => Z i.val ω) (C * cloudRate (Module.finrank ℝ E) n) := by
  simpa only [treeRate,ite_eq_right (show Module.finrank ℝ E ≠ 2 by omega)] using
    hw.region (by omega) ho hc hD hr hf he ha hb hh

#print axioms Draws.region
#print axioms Draws.region_high

end NonLocalLib.Kernel.MassAssignment
