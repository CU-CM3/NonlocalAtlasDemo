module

public import NonLocalLib.Application.N4MeshLinear
public import NonLocalLib.Application.N4MeshDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-order translation control and density for continuous affine elements
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}


def tip (Ω : Set E) (A : ℝ) (z : E) : E → ℝ :=
  Ω.indicator (fun _ => (A*‖z‖)^2)

omit [NormedSpace ℝ E] in
theorem tip_pays (hout : ∀ x ∉ Ω, u x = 0)
    (hl : ∀ x y, |u x-u y| ≤ A*dist x y) (z x : E) :
    Pays u (tip Ω A) z x := by
  have hn : 0 ≤ tip Ω A z x := indicator_nonneg (fun _ _ => sq_nonneg _) x
  refine ⟨hn,?_⟩
  by_cases hx : x ∈ Ω
  · left
    unfold tip
    rw [indicator_of_mem hx,← sq_abs]
    have h := hl (z+x) x
    rw [dist_eq_norm,add_sub_cancel_right] at h
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  right
  simpa [hout x hx] using hn

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [NormedSpace ℝ E] in
theorem tip_int (ho : IsOpen Ω) (hΩ : μ Ω ≠ ⊤) (A : ℝ) (z : E) (_hz : ‖z‖ ≤ 1) :
    Integrable (tip Ω A z) μ ∧
      (∫ x, tip Ω A z x ∂μ) ≤ (μ.real Ω*A^2)*‖z‖^(2:ℝ) := by
  unfold tip
  refine ⟨(integrableOn_const hΩ).integrable_indicator ho.measurableSet,?_⟩
  rw [integral_indicator_const _ ho.measurableSet,smul_eq_mul,rpow_two]
  exact le_of_eq (by ring)

variable [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure]

theorem linear (ho : IsOpen Ω) (hΩ : μ Ω ≠ ⊤) (hR : 0 ≤ R) (hs : 0 < s)
    (hl : s < 1) : Dense μ s Ω R (fun M => M.P1) := by
  apply dense_of_control (D := fun L => 2*(μ.real Ω*(L+2*L*R)^2)) ho hs
    (show 2*s < 2 by linarith)
  intro L B h f M hh hf ht hsf hi
  have ha := M.lin_approx μ ho hR hh.1 hf ht hi
  refine ⟨M.lin f,(M.lin_global ho hR hf hi).1,
    ha.admit ho hΩ ht hsf hi hh hs (by linarith)
      (pay_shift (ha.base ho hΩ ht hi).1 (fun z => Eventually.of_forall
        (tip_pays ?_ (M.lin_lip ho hR hf hi) z)) (tip_int ho hΩ _))⟩
  intro x hx
  rw [Pi.sub_apply,ht.out hx,M.lin_zero f hx,sub_zero]

#print axioms linear

end NonLocalLib.Application.N4.Conforming
