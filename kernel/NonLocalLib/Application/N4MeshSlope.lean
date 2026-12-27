module

public import NonLocalLib.Application.N4MeshGlue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A slope bound from an inball and a finite closed cover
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


theorem OnCell.slope (hu : OnCell K u) (hr : 0 < r) (hb : closedBall a r ⊆ K)
    (hb' : ∀ x ∈ K, ∀ y ∈ K, |u x-u y| ≤ C*r)
    (hx : x ∈ K) (hy : y ∈ K) :
    |u x-u y| ≤ C*dist x y := by
  by_cases he : x = y
  · simp [he]
  obtain ⟨T,hT⟩ := hu
  let w := (r/dist x y) • (x-y)
  have hd := dist_pos.mpr he
  have hw : w+a ∈ K := by
    apply hb
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right]
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r/dist x y),
      ← dist_eq_norm,div_mul_cancel₀ _ hd.ne']
  have ha := hb (mem_closedBall_self hr.le)
  have h := hb' _ hw _ ha
  rw [hT _ hw _ ha,add_sub_cancel_right] at h
  unfold w at h
  rw [map_smul,smul_eq_mul,← hT _ hx _ hy,abs_mul,abs_of_pos (by positivity : 0 < r/dist x y),
    div_mul_eq_mul_div,div_le_iff₀ hd] at h
  apply le_of_mul_le_mul_left _ hr
  linarith only [h]

namespace Grid

theorem glue (M : Grid Ω R h) (ho : IsOpen Ω) (hc : 0 ≤ C)
    (hout : ∀ x ∉ Ω, u x = 0)
    (hcell : ∀ K ∈ M.cells, ∀ x ∈ K, ∀ y ∈ K, |u x-u y| ≤ C*dist x y) :
    Continuous u ∧ ∀ x y, |u x-u y| ≤ C*dist x y := by
  apply global_slope
  intro x
  have h : ∀ᶠ y in 𝓝 x, ∀ K ∈ M.cells, y ∈ K → x ∈ K := by
    apply M.cells.finite_toSet.eventually_all.mpr
    intro K hK
    by_cases hx : x ∈ K
    · exact Eventually.of_forall fun _ _ => hx
    filter_upwards [(M.closed K hK).isOpen_compl.mem_nhds hx] with y hy
    exact fun hh => (hy hh).elim
  have ha : ∀ᶠ y in 𝓝 x, x ∈ Ω → y ∈ Ω := by
    by_cases hx : x ∈ Ω
    · filter_upwards [ho.mem_nhds hx] with y hy
      exact fun _ => hy
    exact Eventually.of_forall fun _ h => (hx h).elim
  filter_upwards [h,ha] with y hy hg
  by_cases h' : y ∈ Ω
  · obtain ⟨K,hK,hKy⟩ := M.cover _ h'
    exact hcell K hK _ (hy K hK hKy) y hKy
  rw [hout x (mt hg h'),hout y h',sub_zero,abs_zero]
  exact mul_nonneg hc dist_nonneg

end Grid

end NonLocalLib.Application.N4.Conforming
