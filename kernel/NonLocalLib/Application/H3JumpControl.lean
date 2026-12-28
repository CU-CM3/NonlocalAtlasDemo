module

public import NonLocalLib.Application.H3JumpPacking
public import NonLocalLib.Application.H3JumpTwice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# H3 · A summable bound over arbitrary disjoint short cells

The cost of two excursions in a cell is a vanishing factor times
its length in operational time. Summation will also work for very
uneven random lengths after conditioning on the renewal process.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

def Control (P : Measure Ω) (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (r a η δ : ℝ) :=
  ∀ k m : ℕ, (m:ℝ)/r ≤ δ →
    P.real (escape (shift Y k) F a m) ≤ η ∧
    P.real (twice (shift Y k) F a m) ≤ η*((m:ℝ)/r)

namespace Sample
variable (p : Sample P Y)
include p

theorem maximal_small (hs : SpatialMarginals Unit P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t))
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) (he : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ k m : ℕ, (m:ℝ)/u n ≤ δ →
      P.real (escape (shift Y k) (B (u n)) ε m) ≤ η := by
  obtain ⟨d,hd,hh⟩ := Direct.short p.meas p.indep p.same hs hc ha hu
    (half_pos he) (ENNReal.ofReal_pos.mpr (half_pos hη))
  refine ⟨d,hd,?_⟩
  filter_upwards [hu.eventually (eventually_gt_atTop 0),hh] with n hn h
  intro k m hm
  have aux : ∀ j ≤ m, P.real (far (shift Y k) (B (u n)) (ε/2) j) ≤ η/2 := by
    intro j hj
    rw [p.far_shift]
    have hj' : (j:ℝ)/u n ≤ d :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hj) hn.le).trans hm
    have hb := h 0 (0+(j:ℝ)/u n) (by simpa [abs_of_nonneg (show 0 ≤ (j:ℝ)/u n by positivity)] using hj')
    rw [Direct.shifted p.meas p.indep p.same B hn le_rfl] at hb
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (half_pos hη).le).mp hb.le
  simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using
    (p.shifted k).max_real (half_pos hη).le aux

theorem control (hs : SpatialMarginals Unit P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t))
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) (he : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, Control P Y (B (u n)) (u n) ε η δ := by
  obtain ⟨d,hd,hh⟩ := p.maximal_small hs hc ha hu (show 0 < ε/4 by positivity)
    (show (0:ℝ) < 1/2 by norm_num)
  let v := min η (η*d/4)
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨δ,hδ,h'⟩ := p.maximal_small hs hc ha hu he hv
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu.eventually (eventually_gt_atTop 0),hh,h'] with n hn h h'
  intro k m hm
  refine ⟨(h' k m hm).trans (min_le_left _ _),?_⟩
  have hp (i : ℕ) : P.real (escape (shift (shift Y k) i) (B (u n)) ε m) ≤ v := by
    have eq : shift (shift Y k) i = shift Y (k+i) := by
      funext j
      simp only [shift,add_assoc]
    rw [eq]
    exact h' _ _ hm
  apply ((p.shifted k).second hv.le hp).trans
  have hl := (p.shifted k).linear (show 0 ≤ ε/4 by positivity) (mul_pos hd hn)
    (F := B (u n)) (fun j hj => h k j ((div_le_iff₀ hn).mpr hj))
  have hx (j : ℕ) (hj : j ≤ m) :
      P.real (far (shift Y k) (B (u n)) (2*(ε/4)) j) ≤ 2*((m:ℝ)/(d*u n)) :=
    (hl j).trans (by gcongr)
  have hb := (p.shifted k).max_real (by positivity) hx
  rw [show 2*(2*(ε/4)) = ε by ring] at hb
  apply (mul_le_mul hb (min_le_right _ _) hv.le (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

#print axioms control
end Sample

end NonLocalLib.Application.H3.Jump
