module

public import NonLocalLib.Application.F5ScaleClean
public import NonLocalLib.Application.F5ScaleMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, compactness of minimizing sets from two-phase density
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

/-- Signed distance to the two measure supports, independent of the
chosen point values of an indicator on its null set. -/
def signed (E : Set X) (x : X) := infDist x (phase Eᶜ) - infDist x (phase E)

theorem signed_at (hx : x ∈ edge E) : signed E x = 0 := by
  have h := on_edge hx
  rw [signed,infDist_zero_of_mem h.1,infDist_zero_of_mem h.2,sub_zero]

theorem signed_dist (E : Set X) (x y : X) :
    dist (signed E x) (signed E y) ≤ 2 * dist x y := by
  simpa [signed,one_add_one_eq_two] using ((lipschitz_infDist_pt (phase Eᶜ)).sub
    (lipschitz_infDist_pt (phase E))).dist_le_mul x y

theorem signed_cont (E : Set X) : Continuous (signed E) :=
  (lipschitz_infDist_pt (phase Eᶜ)).continuous.sub (lipschitz_infDist_pt (phase E)).continuous

theorem sign_members (he : MeasurableSet E) :
    ∀ᵐ x ∂vol, (x ∈ E → 0 ≤ signed E x) ∧ (x ∉ E → signed E x ≤ 0) := by
  filter_upwards [on_support he,on_support he.compl] with x h₁ h₂
  constructor
  · intro hx
    rw [signed,infDist_zero_of_mem (h₁ hx),sub_zero]
    exact infDist_nonneg
  intro hx
  rw [signed,infDist_zero_of_mem (h₂ hx)]
  exact sub_nonpos.mpr infDist_nonneg

theorem near_edge (he : MeasurableSet E) (hb : (0:X) ∈ edge E) (hs : |signed E x| < r) :
    ∃ y ∈ edge E, dist x y < r := by
  obtain ⟨h₀,h₁⟩ := on_edge hb
  have hc : x ∈ phase E ∪ phase Eᶜ := by rw [phases_cover he];exact mem_univ _
  have hx : infDist x (phase E) < r ∧ infDist x (phase Eᶜ) < r := by
    have ha := (abs_nonneg _).trans_lt hs
    rw [signed,abs_lt] at hs
    rcases hc with hc|hc
    · rw [infDist_zero_of_mem hc] at hs ⊢
      exact ⟨ha,by linarith⟩
    rw [infDist_zero_of_mem hc] at hs ⊢
    exact ⟨by linarith,ha⟩
  obtain ⟨v,hv,hv'⟩ := (infDist_lt_iff ⟨_,h₀⟩).mp hx.1
  obtain ⟨w,hw,hw'⟩ := (infDist_lt_iff ⟨_,h₁⟩).mp hx.2
  obtain ⟨y,hy,hy'⟩ := crosses (S:=ball x r) he (convex_ball x r).isPreconnected
    ⟨v,mem_ball'.mpr hv',hv⟩ ⟨w,mem_ball'.mpr hw',hw⟩
  exact ⟨y,hy',mem_ball'.mp hy⟩

#print axioms signed_at
#print axioms signed_dist
#print axioms signed_cont
#print axioms sign_members
#print axioms near_edge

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

theorem extract_signed (hb : ∀ j, (0:X) ∈ edge (A j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : X → ℝ, Continuous u ∧
      LocalLimit (fun j => signed (A (φ j))) u := by
  apply tail_compact (f:=fun j => signed (A j))
  · intro R _ ε hε
    refine ⟨min 1 (ε/2),⟨lt_min zero_lt_one (by positivity),min_le_left _ _⟩,?_⟩
    exact Eventually.of_forall fun j x y _ _ hd =>
      (signed_dist (A j) x y).trans_lt (by linarith [lt_min_iff.mp hd |>.2])
  intro x
  refine ⟨2 * ‖x‖,Eventually.of_forall fun j => ?_⟩
  have h := signed_dist (A j) x 0
  rwa [signed_at (hb j),dist_zero_right,Real.norm_eq_abs,dist_zero_right] at h

theorem signed_value (hu : LocalLimit (fun j => signed (A j)) u) (x : X) :
    Tendsto (fun j => signed (A j) x) atTop (𝓝 (u x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu (‖x‖+1) (by positivity) ε hε] with i hi
  exact hi x (by linarith)

def positivePhase (u : X → ℝ) := {x | 0 < u x}

theorem phase_limit (he : ∀ i, MeasurableSet (A i))
    (hu : LocalLimit (fun j => signed (A j)) u)
    (hz : ∀ᵐ x ∂vol, u x ≠ 0) :
    setLimit A (positivePhase u) := by
  filter_upwards [hz,ae_all_iff.mpr (fun j => sign_members (he j))] with x hx h
  rcases hx.lt_or_gt with hs|hs
  · filter_upwards [(signed_value hu x).eventually (gt_mem_nhds hs)] with j hj
    exact iff_of_false (fun hm => (not_le.mpr hj) ((h j).1 hm)) (not_lt.mpr hs.le)
  filter_upwards [(signed_value hu x).eventually (lt_mem_nhds hs)] with j hj
  exact iff_of_true (by by_contra hn;exact (not_le.mpr hj) ((h j).2 hn)) hs

#print axioms extract_signed
#print axioms signed_value
#print axioms phase_limit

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

def field (s : ℝ) (B E : Set X) (x : X) :=
  (∫⁻ y, pairs s B E (x,y) ∂vol) + ∫⁻ y, pairs s B E (y,x) ∂vol

theorem pair_field (s : ℝ) (hb : MeasurableSet B) (he : MeasurableSet E) :
    Measurable (field s B E) ∧
    (∫⁻ x, field s B E x ∂vol) = perimeter s B E + perimeter s B E := by
  have h := pairMeasurable s hb he
  have h₁ := h.lintegral_prod_right' (ν:=vol)
  have h₂ := (h.comp measurable_swap).lintegral_prod_right' (ν:=vol)
  refine ⟨h₁.add h₂,?_⟩
  unfold field perimeter
  rw [lintegral_add_left h₁,← lintegral_prod _ h.aemeasurable,
    ← lintegral_prod_symm _ h.aemeasurable]

theorem finite_liminf [NeZero n] (hs : 0 < s) (hs' : s < 1) (hr : 1 ≤ R)
    (he : ∀ j, MeasurableSet (A j)) (hm : ∀ j, minimizes s (A j)) :
    ∀ᵐ x ∂vol, liminf (fun j => field s (ball 0 R) (A j) x) atTop < ∞ := by
  let B := ball (0:X) R
  have m (j : ℕ) := (pair_field s (measurableSet_ball (x:=(0:X)) (ε:=R)) (he j)).1
  have h (j : ℕ) : perimeter s B (A j) ≤ perimeter s B B :=
    ((hm j) B measurableSet_ball isBounded_ball _ ((he j).inter measurableSet_ball.compl)
      (fun _ hx => ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩)).trans (outside s B (A j))
  have ha : (∀ᶠ j in atTop, (∫⁻ x, field s B (A j) x ∂vol) ≤
      perimeter s B B + perimeter s B B) := by
    refine Eventually.of_forall fun j => ?_
    rw [(pair_field s measurableSet_ball (he j)).2]
    exact add_le_add (h j) (h j)
  have hi := finite_ball (n:=n) hs hs' hr
  apply ae_lt_top (Measurable.liminf m)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hi,hi⟩)
    ((lintegral_liminf_le m).trans ((liminf_le_liminf ha).trans_eq (liminf_const _)))

#print axioms pair_field
#print axioms finite_liminf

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

def twoSided (E : Set X) (c : ℝ) : Prop :=
  ∀ x ∈ edge E, ∀ r > 0,
    c*r^n ≤ (vol).real (E ∩ ball x r) ∧ c*r^n ≤ (vol).real (Eᶜ ∩ ball x r)

theorem all_balls [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) (x : X) (r : ℝ) :
    Minimal s (ball x r) E :=
  ⟨NonLocalLib.Application.F5Control.finite hs hs' he hm isBounded_ball,
    fun F hF => hm _ measurableSet_ball isBounded_ball F hF.1 hF.2⟩

theorem uniform_density (n : ℕ) [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    ∃ c > (0:ℝ), ∀ E : Set (Space n), MeasurableSet E → minimizes s E → twoSided E c := by
  obtain ⟨c,hc,h⟩ := density n hs hs'
  refine ⟨c,hc,?_⟩
  intro E he hm x hx r hr
  have hh := (h (ball x r) E he x hx r hr).2 measurableSet_ball (all_balls hs hs' he hm x r)
  exact ⟨hh.1 inter_subset_right,hh.2 inter_subset_right⟩

theorem twoSided.local_mass (hd : twoSided E c) (he : MeasurableSet E)
    (hb : (0:X) ∈ edge E) (hr : 0 < r) (h : |signed E x| < r) :
    c*r^n ≤ (vol).real (E ∩ ball x (2*r)) ∧ c*r^n ≤ (vol).real (Eᶜ ∩ ball x (2*r)) := by
  obtain ⟨y,hy,hy'⟩ := near_edge he hb h
  have hs : ball y r ⊆ ball x (2*r) := by
    intro z hz
    rw [mem_ball'] at hz ⊢
    exact (dist_triangle _ y _).trans_lt (by linarith)
  have hi (F : Set X) : (vol).real (F ∩ ball y r) ≤ (vol).real (F ∩ ball x (2*r)) :=
    measureReal_mono (inter_subset_inter_right _ hs)
      (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
  exact ⟨(hd y hy r hr).1.trans (hi _),(hd y hy r hr).2.trans (hi _)⟩

#print axioms all_balls
#print axioms uniform_density
#print axioms twoSided.local_mass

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

theorem lower_integral {S : Set X} {q : ℝ} (f : X → ℝ≥0∞) (h : c ≤ (vol).real S)
    (hf : ∀ y ∈ S, ENNReal.ofReal q ≤ f y) (hm : MeasurableSet S) :
    ENNReal.ofReal q * ENNReal.ofReal c ≤ ∫⁻ y, f y ∂vol := by
  have h0 : ENNReal.ofReal c ≤ vol S :=
    (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le
  refine (mul_le_mul_right h0 _).trans ?_
  rw [← setLIntegral_const]
  exact (lintegral_mono_ae ((ae_restrict_mem hm).mono hf)).trans (setLIntegral_le_lintegral _ _)

theorem phase_cost (hs : 0 < s) (he : MeasurableSet E) (hx : x ∈ B)
    (h : c ≤ (vol).real (E ∩ ball x r) ∧ c ≤ (vol).real (Eᶜ ∩ ball x r)) :
    ENNReal.ofReal (r ^ (-(n:ℝ) - s)) * ENNReal.ofReal c ≤ field s B E x := by
  have hk (y : X) (hy : y ∈ ball x r) (hne : y ≠ x) :
      r ^ (-(n:ℝ) - s) ≤ ‖y-x‖ ^ (-(n:ℝ) - s) := by
    rw [mem_ball,dist_eq_norm] at hy
    exact Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hne) hy.le
      (sub_nonpos.mpr (le_trans (neg_nonpos.mpr (by positivity)) hs.le))
  by_cases hxe : x ∈ E
  · refine le_add_right (lower_integral _ h.2 ?_ (he.compl.inter measurableSet_ball))
    rintro y ⟨hy,hb⟩
    rw [pairs,indicator_of_mem (by exact ⟨hxe,hy,Or.inl hx⟩),norm_sub_rev]
    exact ENNReal.ofReal_le_ofReal (hk y hb (fun hz => hy (hz ▸ hxe)))
  refine le_add_left (lower_integral _ h.1 ?_ (he.inter measurableSet_ball))
  rintro y ⟨hy,hb⟩
  rw [pairs,indicator_of_mem (by exact ⟨hy,hxe,Or.inr hx⟩)]
  exact ENNReal.ofReal_le_ofReal (hk y hb (fun hz => hxe (hz ▸ hy)))

#print axioms lower_integral
#print axioms phase_cost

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

theorem cost_diverges (n : ℕ) (hs : 0 < s) (hc : 0 < c) {U : ℝ≥0∞} (hu : U < ∞)
    (h : ∀ r > (0:ℝ), ENNReal.ofReal ((2*r)^(-(n:ℝ)-s)) * ENNReal.ofReal (c*r^n) ≤ U) :
    False := by
  have h₁ (r : ℝ) (hr : 0 < r) :
      2 ^ (-(n:ℝ)-s) * c ≤ U.toReal * r^s := by
    have hv := h r hr
    rw [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_iff_le_toReal hu.ne,
      Real.mul_rpow (by norm_num) hr.le,Real.rpow_sub hr,Real.rpow_neg hr.le,Real.rpow_natCast] at hv
    field_simp at hv
    linarith
  have ht : Tendsto (fun r : ℝ => U.toReal * r^s) (𝓝[>] 0) (𝓝 0) := by
    have ht' := (Real.continuous_rpow_const hs.le)
    simpa [Real.zero_rpow hs.ne'] using (ht'.continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto.const_mul U.toReal)
  have hh := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun r hr => h₁ r hr)
  exact not_le.mpr (by positivity) hh

theorem null_edge [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : ∀ j, MeasurableSet (A j)) (hm : ∀ j, minimizes s (A j))
    (hb : ∀ j, (0:X) ∈ edge (A j)) (hu : LocalLimit (fun j => signed (A j)) u) :
    ∀ᵐ x ∂vol, u x ≠ 0 := by
  obtain ⟨c,hc,hd⟩ := uniform_density n hs hs'
  filter_upwards [ae_all_iff.mpr (fun k : ℕ =>
    finite_liminf hs hs' (show 1 ≤ (k:ℝ)+1 by simp) he hm)] with x hx
  intro hz
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  have hx' : x ∈ ball (0:X) (k+1:ℝ) := mem_ball_zero_iff.mpr (by linarith)
  apply cost_diverges n hs hc (hx k)
  intro r hr
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [(signed_value hu x).eventually (ball_mem_nhds _ hr)] with j hj
  rw [hz,dist_zero_right,Real.norm_eq_abs] at hj
  exact phase_cost hs (he j) hx' ((hd _ (he j) (hm j)).local_mass (he j) (hb j) hr hj)

#print axioms cost_diverges
#print axioms null_edge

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

theorem hit_volume (he : ∀ j, MeasurableSet (A j)) (hd : MeasurableSet D)
    (hz : setLimit A D) (hf : vol B ≠ ∞) :
    Tendsto (fun j => vol (A j ∩ B)) atTop (𝓝 (vol (D ∩ B))) := by
  have hg : Tendsto (fun j => ∫⁻ x, (A j).indicator 1 x ∂(vol).restrict B)
      atTop (𝓝 (∫⁻ x, D.indicator 1 x ∂(vol).restrict B)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun i => measurable_one.indicator (he i))
      (fun i => ae_of_all _ (indicator_le_self _ _)) ?_ ?_
    · simpa
    filter_upwards [ae_restrict_of_ae hz] with x hx
    apply EventuallyEq.tendsto
    filter_upwards [hx] with j hj
    simp only [indicator,hj]
  simpa only [lintegral_indicator_one (he _),lintegral_indicator_one hd,
    Measure.restrict_apply (he _),Measure.restrict_apply hd] using hg

theorem local_of_pointwise (he : ∀ j, MeasurableSet (A j)) (hd : MeasurableSet D)
    (hz : setLimit A D) : localL1 A D := by
  have h : setLimit (fun j => symmDiff (A j) D) ∅ := by
    filter_upwards [hz] with x hx
    filter_upwards [hx] with j hj
    simp [mem_symmDiff,hj]
  intro r _
  simpa only [inter_comm (ball _ _), empty_inter,measure_empty] using
    hit_volume (fun j => (he j).symmDiff hd) MeasurableSet.empty h
      (measure_ball_lt_top (μ:=vol) (x:=0) (r:=r)).ne

theorem compact_minima [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : ∀ j, MeasurableSet (A j)) (hm : ∀ j, minimizes s (A j))
    (hb : ∀ j, (0:X) ∈ edge (A j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : X → ℝ, Continuous u ∧
      LocalLimit (fun j => signed (A (φ j))) u ∧
      setLimit (A ∘ φ) (positivePhase u) ∧ localL1 (A ∘ φ) (positivePhase u) := by
  obtain ⟨φ,hφ,u,hc,hu⟩ := extract_signed hb
  have hz := null_edge (A:=A ∘ φ) hs hs' (fun j => he _) (fun j => hm _) (fun j => hb _) hu
  have hp := phase_limit (A:=A ∘ φ) (fun _ => he _) hu hz
  have ho : IsOpen (positivePhase u) := isOpen_lt continuous_const hc
  exact ⟨φ,hφ,u,hc,hu,hp,local_of_pointwise (fun _ => he _) ho.measurableSet hp⟩

#print axioms hit_volume
#print axioms local_of_pointwise
#print axioms compact_minima

end NonLocalLib.Application.F5.Reduction
