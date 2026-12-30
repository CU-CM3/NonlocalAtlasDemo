module

public import NonLocalLib.Application.F5ReductionCompactness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, translation invariance along the blow-up axis
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

theorem ball_phase : x ∈ phase E ↔ ∀ r > 0, 0 < vol (E ∩ ball x r) := by
  rw [phase,Measure.mem_support_iff_forall]
  constructor
  · intro h r hr
    have h' := h _ (ball_mem_nhds x hr)
    rwa [Measure.restrict_apply measurableSet_ball,inter_comm] at h'
  intro h U hu
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp hu
  apply lt_of_lt_of_le _ (measure_mono hi)
  rw [Measure.restrict_apply measurableSet_ball,inter_comm]
  exact h r hr

theorem phase_recenter (v : X) : x ∈ phase (recenter v E) ↔ v+x ∈ phase E := by
  rw [ball_phase,ball_phase]
  have hh r : recenter v E ∩ ball x r = (fun z => v+z) ⁻¹' (E ∩ ball (v+x) r) := by
    ext z
    simp only [recenter,mem_inter_iff,mem_preimage,mem_ball,dist_add_left]
  simp only [hh,measure_preimage_add]

theorem phase_dilate (hr : 0 < r) : r • x ∈ phase (r • E) ↔ x ∈ phase E := by
  rw [ball_phase,ball_phase]
  have h0 : 0 < ENNReal.ofReal (r ^ Module.finrank ℝ X) := ENNReal.ofReal_pos.mpr (by positivity)
  have hd t : r • E ∩ ball (r • x) (r*t) = r • (E ∩ ball x t) := by
    rw [← dilate_ball hr,smul_set_inter₀ hr.ne']
  constructor
  · intro h t ht
    have hc := h _ (mul_pos hr ht)
    rw [hd,Measure.addHaar_smul_of_nonneg volume hr.le] at hc
    by_contra! hz
    rw [nonpos_iff_eq_zero.mp hz,mul_zero] at hc
    exact lt_irrefl _ hc
  intro h t ht
  rw [← mul_div_cancel₀ t hr.ne',hd,Measure.addHaar_smul_of_nonneg volume hr.le]
  exact ENNReal.mul_pos h0.ne' (h _ (div_pos ht hr)).ne'

theorem gap_affine {g : X → X} (hg : Function.Surjective g)
    (h : ∀ x, x ∈ E ↔ g x ∈ F) (he : E.Nonempty) (hr : 0 < r)
    (hd : ∀ x y, dist (g x) (g y) = r*dist x y) (x : X) :
    infDist (g x) F = r*infDist x E := by
  obtain ⟨y,hy⟩ := he
  apply le_antisymm
  · rw [mul_comm,← div_le_iff₀ hr,le_infDist ⟨y,hy⟩]
    intro z hz
    rw [div_le_iff₀ hr,mul_comm,← hd]
    exact infDist_le_dist_of_mem ((h _).mp hz)
  rw [le_infDist ⟨g y,(h _).mp hy⟩]
  intro z hz
  obtain ⟨w,rfl⟩ := hg z
  rw [hd]
  exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem ((h _).mpr hz)) hr.le

#print axioms ball_phase
#print axioms phase_recenter
#print axioms phase_dilate
#print axioms gap_affine

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

def cone (E : Set X) : Prop := ∀ r : ℝ, 0 < r → r • E = E

theorem move_signed (he : v ∈ edge E) (t : X) (x : X) :
    signed (recenter t E) x = signed E (t+x) := by
  have h (F : Set X) (hv : v ∈ phase F) :
      infDist (t+x) (phase F) = infDist x (phase (recenter t F)) := by
    have hg : Function.Surjective (fun y => t+y) := fun y => ⟨y-t,by abel⟩
    have h0 : v-t ∈ phase (recenter t F) := by rw [phase_recenter,add_sub_cancel]; exact hv
    simpa only [one_mul] using gap_affine (E:=phase (recenter t F)) (F:=phase F) hg
      (fun _ => phase_recenter t) ⟨_,h0⟩ zero_lt_one (by simp) x
  have hh := on_edge he
  unfold signed
  rw [h E hh.1,h Eᶜ hh.2]
  rfl

theorem scale_signed (he : v ∈ edge E) (hr : 0 < r) (x : X) :
    signed (r • E) (r • x) = r * signed E x := by
  have h (F : Set X) (hv : v ∈ phase F) :
      infDist (r • x) (phase (r • F)) = r * infDist x (phase F) := by
    have hg : Function.Surjective (fun y : X => r • y) := fun y =>
      ⟨r⁻¹ • y,smul_inv_smul₀ hr.ne' y⟩
    exact gap_affine hg (fun _ => (phase_dilate hr).symm) ⟨v,hv⟩ hr
      (by simp [dist_smul₀,abs_of_pos hr]) x
  have eq : (r • E)ᶜ = r • Eᶜ := by
    ext z
    simp only [mem_compl_iff,mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have hh := on_edge he
  rw [signed,eq,h E hh.1,h Eᶜ hh.2,signed,mul_sub]

theorem cone.move (h : cone E) (v : X) (hl : 0 < L) :
    L • recenter v E = recenter (L • v) E := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hl.ne',recenter,recenter,mem_preimage,mem_preimage,
    ← smul_mem_smul_set_iff₀ hl.ne' E (v + L⁻¹ • x),smul_add,smul_inv_smul₀ hl.ne',h L hl]

theorem cone.identity (h : cone E) (he : v ∈ edge E) (x : X)
    (hl : 0 < L) (hq : 0 < 1 + t/L) :
    signed (L • recenter v E) ((1+t/L) • x + t • v) =
      (1+t/L) * signed (L • recenter v E) x := by
  have heq : L • v + ((1+t/L) • x + t • v) = (1+t/L) • (L • v + x) := by
    rw [smul_add,smul_smul,add_mul,div_mul_cancel₀ _ hl.ne',one_mul,add_smul L t v]
    abel
  rw [h.move v hl,move_signed he,heq,move_signed he]
  simpa only [h _ hq] using scale_signed he hq (L • v + x)

#print axioms move_signed
#print axioms scale_signed
#print axioms cone.move
#print axioms cone.identity

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

def atScale (E : Set X) (v : X) (seq : ℕ → ℝ) (i : ℕ) :=
  seq i • recenter v E

/-- Constancy on every axis-parallel line follows at the level of
the signed distance, without a pointwise assumption on set convergence. -/
theorem line_identity (h : cone E) (he : v ∈ edge E)
    (hl : Tendsto seq atTop atTop)
    (hu : LocalLimit (fun j => signed (atScale E v seq j)) u)
    (x : X) (t : ℝ) : u (x+t • v) = u x := by
  let f j := 1+t/seq j
  let z j := f j • x + t • v
  have ht : Tendsto (fun i => t / seq i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have hf : Tendsto f atTop (𝓝 1) := by simpa [f] using ht.const_add 1
  have hv : Tendsto z atTop (𝓝 (x + t • v)) := by
    simpa [z] using (hf.smul_const x).add_const (t • v)
  have hp := (signed_value hu (x+t • v)).dist (hf.mul (signed_value hu x))
  have hq := (hv.dist (tendsto_const_nhds (x:=x+t • v))).const_mul (2:ℝ)
  rw [dist_self,mul_zero] at hq
  rw [one_mul] at hp
  apply dist_le_zero.mp
  refine le_of_tendsto_of_tendsto hp hq ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0),
    hf.eventually (lt_mem_nhds zero_lt_one)] with i hi hi'
  change dist (signed (seq i • recenter v E) (x+t • v))
    ((1+t/seq i)*signed (seq i • recenter v E) x) ≤ _
  rw [← h.identity he x hi hi']
  rw [dist_comm]
  exact signed_dist _ _ _

theorem origin_edge (he : v ∈ edge E) (hl : 0 < L) :
    (0:X) ∈ edge (L • recenter v E) := by
  have h₁ : Boundary (0:X) (recenter v E) := edge_at he
  change Boundary (0:X) (L • recenter v E)
  simpa only [smul_zero] using dilate_boundary hl h₁

#print axioms line_identity
#print axioms origin_edge

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

theorem global_of_balls (he : MeasurableSet E)
    (h : ∀ r > 0, Minimal s (ball 0 r) E) : minimizes s E := by
  intro B _ hb F hf ext
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hr : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
  exact (shrink measurableSet_ball he (h _ hr)
    (hR.trans (ball_subset_ball (le_max_right 1 R)))).2
      (show F ∈ admissible B E from ⟨hf,ext⟩)

theorem min_move [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) (v : X) :
    minimizes s (recenter v E) := by
  refine global_of_balls (recenter_meas v he) ?_
  intro r _
  have h := minimal_at v (all_balls hs hs' he hm v r)
  rwa [recenter_ball] at h

theorem min_scale [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) (hl : 0 < L) :
    minimizes s (L • E) := by
  refine global_of_balls (measurable_dilate hl he) ?_
  intro r _
  have h := dilate_min hl measurableSet_ball he (all_balls hs hs' he hm 0 (r/L))
  rwa [dilate_ball hl,smul_zero,mul_div_cancel₀ _ hl.ne'] at h

theorem min_stable [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : ∀ j, MeasurableSet (A j)) (hm : ∀ j, minimizes s (A j))
    (hd : MeasurableSet D) (hl : localL1 A D) : minimizes s D := by
  refine global_of_balls hd ?_
  intro r hr
  exact exhaustion (L:=fun i => (i:ℝ)) hs hs' hd (Eventually.of_forall he)
    hl (Eventually.of_forall (fun i => all_balls hs hs' (he i) (hm i) 0 i))
    tendsto_natCast_atTop_atTop hr

#print axioms global_of_balls
#print axioms min_move
#print axioms min_scale
#print axioms min_stable

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

theorem stays_edge [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : ∀ j, MeasurableSet (A j)) (hm : ∀ j, minimizes s (A j))
    (hz : ∀ j, (0:X) ∈ edge (A j)) (hd : MeasurableSet D)
    (hl : setLimit A D) (hu : LocalLimit (fun j => signed (A j)) u)
    (hx : u x = 0) : x ∈ edge D := by
  obtain ⟨c,hc,h⟩ := uniform_density n hs hs'
  intro r hr
  have hf := (measure_ball_lt_top (μ:=vol) (x:=x) (r:=r)).ne
  have ht := hit_volume he hd hl hf
  have hq : setLimit (fun j => (A j)ᶜ) Dᶜ := by
    filter_upwards [hl] with z hz
    filter_upwards [hz] with j hj
    exact not_congr hj
  have ht' := hit_volume (fun j => (he j).compl) hd.compl hq hf
  have hpos := half_pos hr
  have hc' : 0 < ENNReal.ofReal (c*(r/2)^n) := ENNReal.ofReal_pos.mpr (by positivity)
  have hv : ∀ᶠ j in atTop, ENNReal.ofReal (c*(r/2)^n) ≤ vol (A j ∩ ball x r) ∧
      ENNReal.ofReal (c*(r/2)^n) ≤ vol ((A j)ᶜ ∩ ball x r) := by
    filter_upwards [(signed_value hu x).eventually (ball_mem_nhds _ hpos)] with j hj
    rw [hx,dist_zero_right,Real.norm_eq_abs] at hj
    have hp := (h _ (he j) (hm j)).local_mass (he j) (hz j) hpos hj
    rw [mul_div_cancel₀ r (by norm_num : (2:ℝ) ≠ 0)] at hp
    exact ⟨(ENNReal.ofReal_le_ofReal hp.1).trans ENNReal.ofReal_toReal_le,
      (ENNReal.ofReal_le_ofReal hp.2).trans ENNReal.ofReal_toReal_le⟩
  exact ⟨hc'.trans_le (ge_of_tendsto ht (hv.mono fun _ h => h.1)),
    hc'.trans_le (ge_of_tendsto ht' (hv.mono fun _ h => h.2))⟩

theorem strict_phase (hu : Continuous u)
    (he : ∀ x, u x = 0 → x ∈ edge (positivePhase u)) (x : X) :
    x ∈ positivePhase u ↔ x ∉ phase (positivePhase u)ᶜ := by
  rw [ball_phase]
  constructor
  · intro hx h
    have ho : IsOpen (positivePhase u) := isOpen_lt continuous_const hu
    obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ho x hx
    have hp := h r hr
    rw [show (positivePhase u)ᶜ ∩ ball x r = ∅ from
      eq_empty_of_forall_notMem (fun _ h => h.1 (hi h.2)),measure_empty] at hp
    exact lt_irrefl _ hp
  intro h
  by_contra hn
  have hh : x ∉ phase (positivePhase u)ᶜ := fun hx => h (ball_phase.mp hx)
  rcases lt_or_eq_of_le (not_lt.mp (show ¬ 0 < u x from hn)) with hg|hg
  · apply hh
    rw [ball_phase]
    intro r hr
    let U := {y | u y < 0} ∩ ball x r
    have ho : IsOpen U := (isOpen_lt hu continuous_const).inter isOpen_ball
    refine (ho.measure_pos vol ⟨x,hg,mem_ball_self hr⟩).trans_le (measure_mono ?_)
    exact fun y hy => ⟨show ¬ 0 < u y from not_lt.mpr (show u y < 0 from hy.1).le,hy.2⟩
  exact hh (on_edge (he _ hg)).2

#print axioms stays_edge
#print axioms strict_phase

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

structure AxialProfile (s : ℝ) (D : Set X) (v : X) : Prop where
  region : IsOpen D
  minimal : minimizes s D
  contact : (0:X) ∈ edge D
  pure : ∀ x, x ∈ D ↔ x ∉ phase Dᶜ
  lines : ∀ (x : X) (t : ℝ), x + t • v ∈ D ↔ x ∈ D

theorem positive_subseq (h : Tendsto seq atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, 0 < seq (φ i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (eventually_gt_atTop 0))
  exact ⟨fun j => N+j,fun _ _ h => Nat.add_lt_add_left h N,fun j => hN _ (Nat.le_add_right N j)⟩

theorem axial_subseq [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) (h : cone E)
    (hv : v ∈ edge E) (hl : Tendsto seq atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Set X, AxialProfile s D v ∧
      localL1 (atScale E v (seq ∘ φ)) D ∧ setLimit (atScale E v (seq ∘ φ)) D := by
  obtain ⟨ψ,hψ,ht⟩ := positive_subseq hl
  let B := atScale E v (seq ∘ ψ)
  have h₁ (j : ℕ) : MeasurableSet (B j) :=
    measurable_dilate (ht j) (recenter_meas v he)
  have h₂ (j : ℕ) : minimizes s (B j) :=
    min_scale hs hs' (recenter_meas v he) (min_move hs hs' he hm v) (ht j)
  have h₃ (j : ℕ) : (0:X) ∈ edge (B j) := origin_edge hv (ht j)
  obtain ⟨φ,hφ,u,hu,hg,hz,hL⟩ := compact_minima hs hs' h₁ h₂ h₃
  have ho : IsOpen (positivePhase u) := isOpen_lt continuous_const hu
  have hz' (x : X) (hx : u x = 0) : x ∈ edge (positivePhase u) :=
    stays_edge hs hs' (fun j => h₁ (φ j)) (fun j => h₂ (φ j)) (fun j => h₃ (φ j))
      ho.measurableSet hz hg hx
  have hz0 : u 0 = 0 := tendsto_nhds_unique (signed_value hg 0)
    (EventuallyEq.tendsto (Eventually.of_forall fun j => signed_at (h₃ (φ j))))
  refine ⟨ψ ∘ φ,hψ.comp hφ,positivePhase u,⟨ho,
    min_stable hs hs' (fun j => h₁ (φ j)) (fun j => h₂ (φ j)) ho.measurableSet hL,
    hz' _ hz0,strict_phase hu hz',?_⟩,hL,hz⟩
  intro x t
  change 0 < u (x+t • v) ↔ 0 < u x
  rw [line_identity h hv (hl.comp (hψ.comp hφ).tendsto_atTop) hg x t]

#print axioms positive_subseq
#print axioms axial_subseq

end NonLocalLib.Application.F5.Reduction
