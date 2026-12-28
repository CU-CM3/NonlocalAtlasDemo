module

public import NonLocalLib.Application.I6SmoothAtoms
public import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · An ordered simplex in arbitrary dimension

Normalize the side length and origin by a common frequency and arbitrary shifts. In the interior the angles are strictly ordered and avoid both endpoints.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Axes
variable (E : Axes d)

structure Chamber (E : Axes d) (T : Board d h C N ι σ) : Prop where
  common : ∀ i j, E.freq i = E.freq j
  domain : body T = {x | (∀ i, E.angle i x ∈ Icc 0 Real.pi) ∧ Monotone (fun i => E.angle i x)}

def back (u : Fin d → ℝ) : Plane d :=
  WithLp.toLp 2 fun i => (u i+E.shift i)/E.freq i

theorem angle_back (u : Fin d → ℝ) (i) : E.angle i (E.back u) = u i := by
  rw [coord]
  change E.freq i*((u i+E.shift i)/E.freq i) - E.shift i = _
  rw [mul_div_cancel₀ _ (E.pos i).ne',add_sub_cancel_right]

theorem back_angle (x) : E.back (fun i => E.angle i x) = x :=
  E.angle_injective (fun i => E.angle_back _ i)

theorem continuous_back : Continuous E.back :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun i => ((continuous_apply i).add continuous_const).div_const _)

namespace Chamber
variable {E} (S : Chamber E T)
include S

theorem constraints {x : Plane d} (hx : x ∈ body T) :
    (∀ i, E.angle i x ∈ Icc 0 Real.pi) ∧ Monotone (fun i => E.angle i x) := by
  rwa [S.domain] at hx

theorem open_point {x : Plane d} (hx : x ∈ interior (body T)) :
    (∀ i, E.angle i x ∈ Ioo 0 Real.pi) ∧ StrictMono (fun i => E.angle i x) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have he (i : Fin d) (t : ℝ) (ht : |t| < r) : x + t • frame d i ∈ body T := by
    apply hb
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      (frame d).orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs]
    exact ht
  have ht : |r/2| < r := by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr
  have hm (i) := S.constraints (he i _ ht)
  constructor
  · intro i
    have h₀ := (S.constraints (he i (-(r/2)) (by rwa [abs_neg]))).1 i
    have h₁ := (hm i).1 i
    rw [angle_add] at h₀ h₁
    exact ⟨by linarith [h₀.1,mul_pos (E.pos i) hr],by linarith [h₁.2,mul_pos (E.pos i) hr]⟩
  intro i j hij
  have h := (hm i).2 hij.le
  change E.angle i _ ≤ E.angle j _ at h
  have e : E.angle j (x+(r/2) • frame d i) = E.angle j x := by
    rw [angle,angle,inner_add_right,real_inner_smul_right,
      (frame d).orthonormal.inner_eq_zero hij.ne',mul_zero,add_zero]
  rw [angle_add,e] at h
  exact (lt_add_of_pos_right _ (mul_pos (E.pos i) (half_pos hr))).trans_le h

theorem boundary {x : Plane d} (hx : x ∈ frontier (body T)) :
    (∃ i, E.angle i x = 0 ∨ E.angle i x = Real.pi) ∨
      ∃ i j, i ≠ j ∧ E.angle i x = E.angle j x := by
  have hc : x ∈ body T := (compact_body T).isClosed.closure_eq ▸ hx.1
  obtain ⟨h₁,h₂⟩ := S.constraints hc
  by_contra! h
  apply hx.2
  rw [mem_interior_iff_mem_nhds,S.domain]
  have hB : ∀ᶠ y in 𝓝 x, ∀ i, E.angle i y ∈ Icc 0 Real.pi := by
    refine eventually_all.mpr fun i => (E.angle_cont i).continuousAt.eventually
      (Icc_mem_nhds (lt_of_le_of_ne (h₁ i).1 (h.1 i).1.symm)
        (lt_of_le_of_ne (h₁ i).2 (h.1 i).2))
  have hM : ∀ᶠ y in 𝓝 x, ∀ i j, i < j → E.angle i y < E.angle j y := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i < j
    · have e : E.angle i x < E.angle j x := lt_of_le_of_ne (h₂ hij.le) (h.2 i j hij.ne)
      filter_upwards [isOpen_lt (E.angle_cont i) (E.angle_cont j) |>.mem_nhds e] with y hy
      exact fun _ => hy
    exact Eventually.of_forall fun _ h0 => (hij h0).elim
  filter_upwards [hB,hM] with y hy hy'
  exact ⟨hy,StrictMono.monotone (fun _ _ hij => hy' _ _ hij)⟩

#print axioms open_point
#print axioms boundary

end Chamber
end Axes

end NonLocalLib.Application.I6.Graded.Fifth
