module

public import NonLocalLib.Application.F5LocalTangents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, minimality and homogeneity of the limiting measure class

Caffarelli, Roquejoffre and Savin, arXiv:0905.1183v1 (2009), pp. 6 and 27.
For Theorem 9.2 the class of the prescribed limit is invariant at every
scale. Its measure interior satisfies literal set equality.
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

/-- Definition 2.2, allowing Lebesgue measurable competitors, with
the exterior fixed pointwise. -/
def minimizesIn (s : ℝ) (B E : Set X) :=
  ∀ F : Set X, NullMeasurableSet F vol → (∀ x ∉ B, x ∈ F ↔ x ∈ E) →
    perimeter s B E ≤ perimeter s B F

theorem minimizesIn.borel (h : minimizesIn s B E) (he : NullMeasurableSet E vol)
    (hb : MeasurableSet B) (ha : E =ᵐ[vol] D) :
    IsMinOn (perimeter s B) (admissible B D) D := by
  intro F hf
  let W := (F ∩ B) ∪ (E \ B)
  have hw : NullMeasurableSet W vol :=
    (hf.1.inter hb).nullMeasurableSet.union (he.diff hb.nullMeasurableSet)
  have hm : ∀ x ∉ B, x ∈ W ↔ x ∈ E := fun x hx => by simp [W,hx]
  have hz : ∀ᵐ x ∂vol, x ∈ W ↔ x ∈ F := by
    filter_upwards [ha] with x hx
    change x ∈ E ↔ x ∈ D at hx
    by_cases hy : x ∈ B
    · simp [W,hy]
    simp [W,hy,hf.2 x hy,hx]
  have hi := h W hw hm
  have h₀ : ∀ᵐ x ∂vol, x ∈ B ↔ x ∈ B := ae_of_all _ fun _ => Iff.rfl
  rwa [perimeter_ae s h₀ ha,perimeter_ae s h₀ hz] at hi

theorem minimalClass.congr_set (h : minimalClass s E)
    (he : NullMeasurableSet E vol) (ha : E =ᵐ[vol] F) : minimalClass s F := by
  intro B hb hd D hu hag
  let W := (D ∩ B) ∪ (E \ B)
  have hw : NullMeasurableSet W vol := (hu.inter hb).union (he.diff hb)
  have hm : ∀ x ∉ B, x ∈ W ↔ x ∈ E := fun x hx => by simp [W,hx]
  have hz : ∀ᵐ x ∂vol, x ∈ W ↔ x ∈ D := by
    filter_upwards [ha] with x hx
    change x ∈ E ↔ x ∈ F at hx
    by_cases hy : x ∈ B
    · simp [W,hy]
    simp [W,hy,hag x hy,hx]
  have hi := h B hb hd W hw hm
  have h₀ : ∀ᵐ x ∂vol, x ∈ B ↔ x ∈ B := ae_of_all _ fun _ => Iff.rfl
  rwa [perimeter_ae s h₀ ha,perimeter_ae s h₀ hz] at hi

theorem dilation_eq (ha : E =ᵐ[vol] F) (hr : 0 < r) : r • E =ᵐ[vol] r • F := by
  simpa [recenter] using scale_ae ha (0:X) hr

theorem convergence_eq (ha : E =ᵐ[vol] F) (hb : D =ᵐ[vol] B)
    (ht : Tendsto seq atTop atTop) (hl : localL1 (fun j => seq j • E) D) :
    localL1 (fun j => seq j • F) B := by
  intro r hr
  apply (hl r hr).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
  exact measure_congr (ae_eq_set_inter (ae_of_all _ fun _ => Iff.rfl)
    (ae_eq_set_symmDiff (dilation_eq ha hj) hb))

#print axioms minimizesIn.borel
#print axioms minimalClass.congr_set
#print axioms dilation_eq
#print axioms convergence_eq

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

/-- The representative that contains precisely the measure-interior
points (Section 4). It is defined directly from the given set. -/
def openPhase (E : Set X) := (phase Eᶜ)ᶜ

theorem openPhase_spec (E : Set X) (x : X) :
    x ∈ openPhase E ↔ ∃ r > 0, vol (ball x r \ E) = 0 := by
  change x ∉ phase Eᶜ ↔ _
  rw [ball_phase]
  simp only [not_forall,not_lt,nonpos_iff_eq_zero]
  simp [sdiff_eq,inter_comm]

theorem openPhase_congr (ha : E =ᵐ[vol] F) : openPhase E = openPhase F := by
  unfold openPhase phase
  rw [Measure.restrict_congr_set (show Eᶜ =ᵐ[vol] Fᶜ from
    ha.mono fun _ h => not_congr h)]

-- claim: F5-t9-2@1
/-- Theorem 9.2, p. 27. The prescribed local L¹ limit is globally
minimizing and dilation invariant as a Lebesgue class. Its measure
interior is an explicit open representative, with exact set equality
under every positive dilation. The result fixes no arbitrary
pointwise choices on a null boundary. -/
theorem theorem92 [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : NullMeasurableSet E vol) (hm : minimizesIn s (ball 0 1) E)
    (hv : (0:X) ∈ edge E) (hd : NullMeasurableSet D vol)
    (ht : Tendsto seq atTop atTop) (hl : localL1 (fun i => seq i • E) D) :
    minimalClass s D ∧ (∀ t > (0:ℝ), t • D =ᵐ[vol] D) ∧ D =ᵐ[vol] openPhase D ∧
      IsOpen (openPhase D) ∧ minimalClass s (openPhase D) ∧ (0:X) ∈ edge (openPhase D) ∧
      cone (openPhase D) := by
  let G := toMeasurable vol E
  let U := toMeasurable vol D
  have hg : MeasurableSet G := measurableSet_toMeasurable _ _
  have hu : MeasurableSet U := measurableSet_toMeasurable _ _
  have h₁ : E =ᵐ[vol] G := he.toMeasurable_ae_eq.symm
  have h₂ : D =ᵐ[vol] U := hd.toMeasurable_ae_eq.symm
  have hm' := unit_finite hs hs' hg (hm.borel he measurableSet_ball h₁)
  have hv' : (0:X) ∈ edge G := edge_common h₁ ▸ hv
  obtain ⟨hmin,h,hrep,hcone⟩ := cone_of_unit hs hs' hg hm' hv' hu ht
    (convergence_eq h₁ h₂ ht hl)
  have hip : openPhase D = positivePhase (signed U) := by
    rw [openPhase_congr (h₂.trans hrep)]
    exact Set.ext fun x => (h.pure x).symm
  rw [hip]
  have hd' := h₂.trans hrep
  refine ⟨(complete_minimum hu hmin).congr_set hu.nullMeasurableSet h₂.symm,?_,hd',
    h.region,complete_minimum h.region.measurableSet h.minimal,h.contact,hcone⟩
  intro t ht'
  have hh := dilation_eq hd' ht'
  rw [hcone t ht'] at hh
  exact hh.trans hd'.symm

#print axioms openPhase_spec
#print axioms openPhase_congr
#print axioms theorem92

end NonLocalLib.Application.F5.Reduction
