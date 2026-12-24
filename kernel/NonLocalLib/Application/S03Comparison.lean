module

public import NonLocalLib.Application.S03Rectangle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# S03 · Absorption and tangential differences

The comparison before integration keeps the normal Hardy term
on the right with a factor 3/8. Height rescaling costs two, so
the term can be absorbed after integration.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S03.Strip
open Set MeasureTheory Filter Topology

variable {u : StripField} {r t : ℝ}

def normal (u : StripField) (t : ℝ) := ‖u t - u 0‖^2 / t^2
def quotient (f : X) (h : ℝ) := ‖shift h f - f‖^2 / h^2

lemma half_mem (ht : t ∈ Ioc 0 r) : t/2 ∈ Ioc 0 r :=
  ⟨half_pos ht.1,(half_lt_self ht.1).le.trans ht.2⟩

def Rows (u : StripField) (r : ℝ) :=
  ∀ t ∈ Ioc 0 r, Integrable (jump u r t)

lemma height (a : Rows u r) (ht : t ∈ Ioc 0 r) :
    ‖u t - u (t/2)‖^2 / t^2 ≤ 32 * energy u r t + 2 * energy u r (t/2) := by
  have h (p : Plane) (hp : p ∈ box t) :
      ‖u t - u (t/2)‖^2 ≤ 2 * (jump u r t p + jump u r (t/2) p) := by
    obtain ⟨v,w,_⟩ := regions ht p hp
    unfold jump
    rw [ite_eq_left v,ite_eq_left w]
    exact pair _ _ _
  have b := area ht.1 (a t ht) (a _ (half_mem ht))
    (jump_pos _ _ _) (jump_pos _ _ _) h
  have ht' := ht.1
  unfold energy row
  field_simp
  linarith only [b]

lemma sideways (a : Rows u r) (ht : t ∈ Ioc 0 r) :
    ‖shift (t/4) (u t) - u t‖^2 / t^2 ≤ 64 * energy u r t := by
  let : Measure.IsAddRightInvariant (volume : Measure Plane) :=
    inferInstanceAs (Measure.IsAddRightInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ)))
  let v : Plane := (0,-(t/4))
  have h (p : Plane) (hp : p ∈ box t) :
      ‖shift (t/4) (u t) - u t‖^2 ≤
        2 * (jump u r t p + jump u r t (p+v)) := by
    obtain ⟨m,_,n⟩ := regions ht p hp
    unfold jump
    rw [ite_eq_left m,ite_eq_left n]
    have b := pair (shift (t/4) (u t)) (u t) (shift p.2 (u p.1))
    have eq : ‖shift (t/4) (u t) - shift p.2 (u p.1)‖ =
        ‖u t - shift (p+v).2 (u (p+v).1)‖ := by
      change _ = ‖u t - shift (p.2 + -(t/4)) (u (p.1 + 0))‖
      rw [add_zero,← sub_eq_add_neg,← (shift (t/4)).norm_map (u t - _),
        map_sub,shift_diff]
    rw [eq,add_comm (‖u t - shift (p+v).2 (u (p+v).1)‖^2)] at b
    exact b
  have b := area ht.1 (a t ht) ((a t ht).comp_add_right v)
    (jump_pos _ _ _) (fun p => jump_pos _ _ _ (p+v)) h
  rw [integral_add_right_eq_self] at b
  have ht' := ht.1
  unfold energy row
  field_simp
  linarith only [b]

lemma normal_recursion (a : Rows u r) (ht : t ∈ Ioc 0 r) :
    normal u t ≤ 3/8 * normal u (t/2) + 96 * energy u r t + 6 * energy u r (t/2) := by
  have h := height a ht
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (tri (u t) (u (t/2)) (u 0)) 2
  have h₂ := sq_nonneg (2*‖u t - u (t/2)‖ - ‖u (t/2) - u 0‖)
  have e : ‖u t - u 0‖^2 ≤
      3*‖u t - u (t/2)‖^2 + 3/2*‖u (t/2) - u 0‖^2 := by linarith
  have key : normal u t ≤ 3*(‖u t - u (t/2)‖^2/t^2) + 3/8*normal u (t/2) := by
    have hp := ht.1
    unfold normal
    field_simp
    linarith only [e]
  linarith only [h,key]

lemma trace_recursion (a : Rows u r) (ht : t ∈ Ioc 0 r) :
    quotient (u 0) (t/4) ≤ 96 * normal u t + 3072 * energy u r t := by
  let T := shift (t/4)
  have h₁ := tri (T (u 0)) (T (u t)) (u 0)
  have h₂ := tri (T (u t)) (u t) (u 0)
  rw [← map_sub,LinearIsometry.norm_map,norm_sub_rev (u 0) (u t)] at h₁
  have z : ‖T (u 0) - u 0‖^2 ≤ 6 * ‖u t - u 0‖^2 + 3 * ‖T (u t) - u t‖^2 := by
    have b : ‖T (u 0) - u 0‖ ≤ 2*‖u t-u 0‖ + ‖T (u t) - u t‖ := by linarith only [h₁,h₂]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) b 2,
      sq_nonneg (‖u t-u 0‖ - ‖T (u t) - u t‖)]
  have key : quotient (u 0) (t/4) ≤ 96 * normal u t + 48 * (‖T (u t) - u t‖^2/t^2) := by
    have hp := ht.1
    unfold quotient normal
    change ‖T (u 0)-u 0‖^2/(t/4)^2 ≤ _
    field_simp
    linarith only [z]
  have c : ‖T (u t) - u t‖^2 / t^2 ≤ 64*energy u r t := sideways a ht
  linarith only [c,key]

end NonLocalLib.Application.S03.Strip
