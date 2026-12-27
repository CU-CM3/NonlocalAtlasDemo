module

public import NonLocalLib.Application.N4MeshWeights
public import NonLocalLib.Application.N4MeshSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The nodal interpolant is continuous across all faces and the exterior boundary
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

namespace Grid

variable (M : Grid Ω R h)


theorem lin_global (ho : IsOpen Ω) (hR : 0 ≤ R) (hf : Regular L B f)
    (hi : cthickening h (tsupport f) ⊆ Ω) :
    M.P1 (M.lin f) ∧ ∀ x y, |M.lin f x-M.lin f y| ≤ (2*L*R)*dist x y := by
  have hc := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hf.nn) hR
  have hout : ∀ x ∉ Ω, M.lin f x = 0 := fun _ h => M.lin_zero f h
  obtain ⟨ha,hg⟩ := M.glue ho hc hout fun K hK x hx y hy =>
    (M.lin_cell hi hK).slope (M.radius K hK)
      ((M.ball K hK).trans interior_subset) (M.lin_oscillation hi hK hf) hx hy
  exact ⟨⟨hout,ha,fun _ hK => M.lin_cell hi hK⟩,hg⟩

theorem lin_approx [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (ho : IsOpen Ω) (hR : 0 ≤ R) (hh : 0 ≤ h) (hf : Regular L B f) (ht : Test Ω f)
    (hi : cthickening h (tsupport f) ⊆ Ω) : Approx μ L B h f (M.lin f) where
  meas := (M.lin_global ho hR hf hi).1.2.1.measurable
  bdd x := by
    by_cases hx : x ∈ Ω
    · obtain ⟨K,hK,hx⟩ := M.cover _ hx
      rw [M.lin_value hi hK hx]
      simpa using M.val_range (f := f) hK hx (c := 0) (A := B)
        (fun a _ => by simpa using hf.bdd a)
    rw [M.lin_zero f hx,abs_zero]
    exact (abs_nonneg _).trans (hf.bdd 0)
  reach x hx := by
    have ho : x ∈ Ω := of_not_not fun h => hx (M.lin_zero f h)
    obtain ⟨K,hK,hx'⟩ := M.cover _ ho
    rw [M.lin_value hi hK hx'] at hx
    exact M.nearby hK hx' hx
  err := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ω
    · obtain ⟨K,hK,hx⟩ := M.cover _ hx
      exact (M.lin_dist hi hK hf hx hx).trans (mul_le_mul_of_nonneg_left
        (M.fine _ hK) hf.nn)
    rw [M.lin_zero f hx,ht.out hx,sub_zero,abs_zero]
    exact mul_nonneg hf.nn hh

theorem lin_lip (ho : IsOpen Ω) (hR : 0 ≤ R) (hf : Regular L B f)
    (hi : cthickening h (tsupport f) ⊆ Ω) (x y : E) :
    |(f-M.lin f) x-(f-M.lin f) y| ≤ (L+2*L*R)*dist x y := by
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.lip x y) ((M.lin_global ho hR hf hi).2 x y))

end Grid

end NonLocalLib.Application.N4.Conforming
