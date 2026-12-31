module

public import NonLocalLib.Application.F5ReductionDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, finite cuts and radial competitors in a single ball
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

/-- Only the part of E inside B is retained. Its full perimeter is
controlled by the touching pairs for E and the cut across ∂B. -/
theorem finite_cut (he : MeasurableSet E) (hb : MeasurableSet B)
    (hi : perimeter s B E ≠ ∞) (hc : perimeter s B B ≠ ∞) :
    finiteAction s (E ∩ B) := by
  intro A _ _
  have h (p : X × X) : pairs s A (E ∩ B) p ≤ pairs s B E p + pairs s B B p := by
    by_cases hp : p.1 ∈ E ∩ B ∧ p.2 ∉ E ∩ B ∧ (p.1 ∈ A ∨ p.2 ∈ A)
    · rw [pairs,indicator_of_mem hp]
      by_cases hx : p.2 ∈ E
      · have hn : p.2 ∉ B := fun h => hp.2.1 ⟨hx,h⟩
        refine le_add_left ?_
        rw [pairs,indicator_of_mem (show p.1 ∈ B ∧ p.2 ∉ B ∧ (p.1 ∈ B ∨ p.2 ∈ B)
          from ⟨hp.1.2,hn,.inl hp.1.2⟩)]
      refine le_add_right ?_
      rw [pairs,indicator_of_mem (show p.1 ∈ E ∧ p.2 ∉ E ∧ (p.1 ∈ B ∨ p.2 ∈ B)
        from ⟨hp.1.1,hx,.inl hp.1.2⟩)]
    rw [pairs,indicator_of_notMem hp]
    exact bot_le
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h)
  rw [lintegral_add_left (pairMeasurable s hb he)]
  exact ENNReal.add_ne_top.mpr ⟨hi,hc⟩

/-- Any cost of F across the exterior introduced by discarding
the complement of B is bounded by the perimeter of the cut. -/
theorem finite_restore (hf : MeasurableSet F) (hb : MeasurableSet B)
    (hi : finiteAction s (F ∩ B)) (hc : perimeter s B B ≠ ∞)
    (hd : Bornology.IsBounded B) : perimeter s B F ≠ ∞ := by
  have h (p : X × X) : pairs s B F p ≤ pairs s B (F ∩ B) p + pairs s B (F \ B) p := by
    by_cases hp : p.1 ∈ F ∧ p.2 ∉ F ∧ (p.1 ∈ B ∨ p.2 ∈ B)
    · rw [pairs,indicator_of_mem hp]
      by_cases hx : p.1 ∈ B
      · refine le_add_right ?_
        rw [pairs,indicator_of_mem (show p.1 ∈ F ∩ B ∧ p.2 ∉ F ∩ B ∧ (p.1 ∈ B ∨ p.2 ∈ B)
          from ⟨⟨hp.1,hx⟩,fun h => hp.2.1 h.1,hp.2.2⟩)]
      refine le_add_left ?_
      rw [pairs,indicator_of_mem (show p.1 ∈ F \ B ∧ p.2 ∉ F \ B ∧ (p.1 ∈ B ∨ p.2 ∈ B)
        from ⟨⟨hp.1,hx⟩,fun h => hp.2.1 h.1,hp.2.2⟩)]
    rw [pairs,indicator_of_notMem hp]
    exact bot_le
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h)
  rw [lintegral_add_left (pairMeasurable s hb (hf.inter hb))]
  exact ENNReal.add_ne_top.mpr ⟨hi _ hb hd,ne_top_of_le_ne_top hc (outside s B F)⟩

#print axioms finite_cut
#print axioms finite_restore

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

theorem preR_unit (hk : 0 < k) (hd : 0 < δ) (x : X) :
    preR k δ x ∈ ball (0:X) 1 ↔ x ∈ ball (0:X) 1 := by
  by_cases h : 1 ≤ ‖x‖
  · simp only [preR,(expand_outer hk hd h).1,one_smul]
  have hi : x ∈ ball (0:X) 1 := by simpa [mem_ball] using lt_of_not_ge h
  refine iff_of_true ?_ hi
  by_contra hn
  have hx : 1 ≤ ‖preR k δ x‖ := by simpa [mem_ball] using hn
  have hh := moveR_after hk hd x
  rw [moveR,(squeeze_outer hk hx δ).1,one_smul] at hh
  exact hn (hh.symm ▸ hi)

/-- A finite local perimeter suffices for the radial competitor.
No control of the perimeter of exterior data is required. -/
theorem local_pair [NeZero n] (hk : 0 < k) (hd : 0 < δ) (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hi : perimeter s (ball (0:X) 1) E ≠ ∞) :
    PairIn s (ball 0 1) E (competitor k δ E) := by
  obtain ⟨K,h₁⟩ := moveR_lip hk hd n
  obtain ⟨L,_,h₂⟩ := preR_lip hk hd n
  let B := ball (0:X) 1
  have hc : perimeter s B B ≠ ∞ := finite_ball hs hs' le_rfl
  have ha := finite_cut he measurableSet_ball hi hc
  have hf := warp_finite h₁ h₂ (moveR_after hk hd) hs (he.inter measurableSet_ball) ha
  have heq : preR k δ ⁻¹' (E ∩ B) = competitor k δ E ∩ B := by
    ext x
    simp only [mem_preimage,mem_inter_iff,competitor,B,preR_unit hk hd x]
  rw [heq] at hf
  have hm : MeasurableSet (competitor k δ E) := he.preimage h₂.continuous.measurable
  refine ⟨measurableSet_ball,isBounded_ball,he,hm,?_,hi,
    finite_restore hm measurableSet_ball hf hc isBounded_ball⟩
  intro x hx
  have h : 1 ≤ ‖x‖ := by simpa [mem_ball] using hx
  simp only [competitor,mem_preimage,preR,(expand_outer hk hd h).1,one_smul]

#print axioms preR_unit
#print axioms local_pair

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

theorem good_inside (he : MeasurableSet E) (hb : MeasurableSet B)
    (hf : perimeter s B E ≠ ∞) : ∀ᵐ x ∂vol, x ∈ B → goodAt s E x := by
  obtain ⟨hm,hu⟩ := pair_field s hb he
  have h : ∀ᵐ x ∂vol, field s B E x < ∞ := ae_lt_top hm (by
    rw [hu]
    exact ENNReal.add_ne_top.mpr ⟨hf,hf⟩)
  filter_upwards [h] with x hx
  intro hg
  have hkernel : Measurable (fun y => ‖y-x‖^(-(n:ℝ)-s)) := by fun_prop
  refine ⟨hkernel.aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (f:=fun y => ‖y-x‖^(-(n:ℝ)-s))
    (ae_of_all _ fun y => by dsimp; positivity)).mpr
  exact (opposite_le_field he hg s).trans_lt hx

/-- Truncate both data sets in the second trace. The common exterior
cancels identically for each positive height. -/
theorem PairIn.trace_difference [NeZero n] (h : PairIn s B E F)
    (hs : 0 < s) (hc : perimeter s B B ≠ ∞) :
    ∀ᵐ x ∂vol, Tendsto (((lifted hs F).difference (lifted hs E)).val x)
      (𝓝[>] 0) (𝓝 (liftMass n s * (bit F x-bit E x))) := by
  have he := lifted_trace hs (h.start.inter h.region) (finite_cut h.start h.region h.finE hc)
  have hf := lifted_trace hs (h.finish.inter h.region) (finite_cut h.finish h.region h.finF hc)
  filter_upwards [trace_sub he hf] with x hx
  have heq : bit F x-bit E x = bit (F ∩ B) x-bit (E ∩ B) x := by
    by_cases hh : x ∈ B
    · simp [bit,hh]
    simp [bit,hh,h.agree x hh]
  rw [heq]
  apply hx.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.restrict_diff (poisson_int hs (show 0 < t from ht) x)

#print axioms good_inside
#print axioms PairIn.trace_difference

end NonLocalLib.Application.F5.Reduction
