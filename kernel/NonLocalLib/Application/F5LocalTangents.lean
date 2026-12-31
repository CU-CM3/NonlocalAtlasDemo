module

public import NonLocalLib.Application.F5LocalRays
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, a prescribed blow-up sequence at a point of contact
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

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

/-- Choose errors summable on an exhaustion and take the resulting
almost everywhere limit of the characteristic functions. -/
theorem point_selection (h : localL1 A E) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ setLimit (A ∘ φ) E := by
  let bad (i j : ℕ) := ball (0:X) ((i:ℝ)+1) ∩ symmDiff (A j) E
  have hm (i : ℕ) : ∃ a : ℕ, ∀ j ≥ a, vol (bad i j) < (2:ℝ≥0∞)⁻¹^i :=
    eventually_atTop.mp ((h ((i:ℝ)+1) (by positivity)).eventually
      (gt_mem_nhds (show (0:ℝ≥0∞) < (2:ℝ≥0∞)⁻¹^i from pos_iff_ne_zero.mpr (pow_ne_zero i (ENNReal.inv_ne_zero.mpr (by norm_num))))))
  choose N hN using hm
  let φ (i : ℕ) := max i (N i)
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono (fun i => le_max_left i (N i))
    tendsto_id
  have hb : ∑' i, vol (bad i (φ i)) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num)
      (tsum_le_tsum (fun i => (hN i _ (le_max_right i (N i))).le))
  refine ⟨φ,ht,?_⟩
  filter_upwards [ae_eventually_notMem (s:=fun i => bad i (φ i)) hb] with x hx
  filter_upwards [hx,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)]
    with i hi hr
  have hball : x ∈ ball (0:X) ((i:ℝ)+1) := by
    rw [mem_ball,dist_zero_right]
    exact hr.trans (lt_add_one _)
  have hm' : x ∉ symmDiff (A (φ i)) E := fun hy => hi ⟨hball,hy⟩
  rw [mem_symmDiff] at hm'
  change x ∈ A (φ i) ↔ x ∈ E
  tauto

#print axioms point_selection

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

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

theorem touch_limit [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 1) E) (hv : (0:X) ∈ edge E)
    (ht : Tendsto seq atTop atTop) (hp : ∀ j, 0 < seq j)
    (hd : MeasurableSet D) (hl : setLimit (fun j => seq j • E) D) : (0:X) ∈ edge D := by
  let A := fun j => seq j • E
  have ha (j) : MeasurableSet (A j) := measurable_dilate (hp j) he
  obtain ⟨c,hc,h⟩ := density n hs hs'
  intro r hr
  have hf := (measure_ball_lt_top (μ:=vol) (x:=(0:X)) (r:=r)).ne
  have h₁ := hit_volume ha hd hl hf
  have hq : setLimit (fun j => (A j)ᶜ) Dᶜ := by
    filter_upwards [hl] with z hz
    filter_upwards [hz] with j hj
    exact not_congr hj
  have h₂ := hit_volume (fun j => (ha j).compl) hd.compl hq hf
  have hc' : 0 < ENNReal.ofReal (c*r^n) := ENNReal.ofReal_pos.mpr (by positivity)
  have hh : ∀ᶠ j in atTop, ENNReal.ofReal (c*r^n) ≤ vol (A j ∩ ball 0 r) ∧
      ENNReal.ofReal (c*r^n) ≤ vol ((A j)ᶜ ∩ ball 0 r) := by
    filter_upwards [ht.eventually (eventually_ge_atTop r)] with j hj
    have hmin : Minimal s (ball 0 (seq j)) (A j) := by
      rw [← dilate_unit (hp j)]
      exact dilate_min (hp j) measurableSet_ball he hm
    have hb : Boundary 0 (A j) := by
      simpa only [smul_zero] using dilate_boundary (hp j) (show Boundary 0 E from hv)
    have hg := (h (ball 0 (seq j)) _ (ha j) _ hb r hr).2 measurableSet_ball hmin
    have hp₁ := hg.1 (inter_subset_right.trans (ball_subset_ball hj))
    have hp₂ := hg.2 (inter_subset_right.trans (ball_subset_ball hj))
    exact ⟨(ENNReal.ofReal_le_ofReal hp₁).trans ENNReal.ofReal_toReal_le,
      (ENNReal.ofReal_le_ofReal hp₂).trans ENNReal.ofReal_toReal_le⟩
  exact ⟨hc'.trans_le (ge_of_tendsto h₁ (hh.mono fun _ h => h.1)),
    hc'.trans_le (ge_of_tendsto h₂ (hh.mono fun _ h => h.2))⟩

#print axioms touch_limit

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

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

/-- Choose the measure interior as the representative of the L¹
limit. The zero direction in AxialProfile has no symmetry content. -/
theorem interior_profile [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) (hv : (0:X) ∈ edge E) :
    AxialProfile s (positivePhase (signed E)) 0 ∧ E =ᵐ[vol] positivePhase (signed E) := by
  have hu : LocalLimit (fun _ : ℕ => signed E) (signed E) := by
    intro R _ ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa using hε
  have hn := null_edge (A:=fun _ => E) hs hs' (fun _ => he) (fun _ => hm) (fun _ => hv) hu
  have hp := phase_limit (A:=fun _ => E) (fun _ => he) hu hn
  have hz : ∀ᵐ x ∂vol, x ∈ E ↔ x ∈ positivePhase (signed E) := by
    filter_upwards [hp] with x hx
    exact hx.exists.choose_spec
  have ho : IsOpen (positivePhase (signed E)) := isOpen_lt continuous_const (signed_cont E)
  have hb (x : X) (hx : signed E x = 0) : x ∈ edge (positivePhase (signed E)) :=
    stays_edge hs hs' (fun _ => he) (fun _ => hm) (fun _ => hv) ho.measurableSet hp hu hx
  refine ⟨⟨ho,(complete_minimum he hm).borel he.nullMeasurableSet hz,edge_common hz ▸ hv,
    strict_phase (signed_cont E) hb,?_⟩,hz⟩
  intro x t
  simp

/-- The scaled limit inherits minimality, contact and the ray estimates
on the one sequence prescribed in Theorem 9.2. -/
theorem cone_of_unit [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 1) E)
    (hv : (0:X) ∈ edge E) (hd : MeasurableSet D)
    (ht : Tendsto seq atTop atTop) (hl : localL1 (fun i => seq i • E) D) :
    minimizes s D ∧ AxialProfile s (positivePhase (signed D)) 0 ∧
      D =ᵐ[vol] positivePhase (signed D) ∧ cone (positivePhase (signed D)) := by
  have hmin := minimal_limit hs hs' he hd hm.2 ht hl
  obtain ⟨ψ,hψ,hp⟩ := positive_subseq ht
  have hl' : localL1 (fun j => seq (ψ j) • E) D :=
    fun r hr => (hl r hr).comp hψ.tendsto_atTop
  obtain ⟨φ,hφ,ha⟩ := point_selection hl'
  have hk := (ht.comp hψ.tendsto_atTop).comp hφ
  have hb := touch_limit hs hs' he hm hv hk (fun j => hp (φ j)) hd ha
  obtain ⟨h,hrep⟩ := interior_profile hs hs' hd hmin hb
  refine ⟨hmin,h,hrep,cone_from_energy h hs hs' he (ray_smooth hs he)
    (unit_ray_energy hs hs' he hm) hk ?_⟩
  filter_upwards [ha,hrep] with x hx hx'
  exact hx.mono fun j hj => hj.trans hx'

#print axioms interior_profile
#print axioms cone_of_unit

end NonLocalLib.Application.F5.Reduction
