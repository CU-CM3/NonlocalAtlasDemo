module

public import NonLocalLib.Application.I6FifthAxes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet values and a positive interior factor on a rectangular base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Axes
variable (E : Axes d)

def region (T : Board d h C N ι σ) :=
  body T = {x | ∀ i, E.angle i x ∈ Icc 0 Real.pi}

variable (hx : E.region T)

include hx in
theorem angles {x : Plane d} (h : x ∈ body T) (i : Fin d) :
    E.angle i x ∈ Icc 0 Real.pi := by
  rw [hx] at h
  exact h i

theorem angle_add (x : Plane d) (i : Fin d) (t : ℝ) :
    E.angle i (x+t • frame d i) = E.angle i x + E.freq i * t := by
  rw [angle,angle,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (frame d).orthonormal.norm_eq_one]
  ring

include hx in
theorem strict {x : Plane d} (h : x ∈ interior (body T)) (i : Fin d) :
    E.angle i x ∈ Ioo 0 Real.pi := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have he (t : ℝ) (ht : |t| < r) :
      E.angle i x + E.freq i * t ∈ Icc 0 Real.pi := by
    rw [← E.angle_add]
    apply E.angles hx _ i
    apply hb
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      (frame d).orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs]
    exact ht
  have hl := (he (-(r/2)) (by rw [abs_neg,abs_of_pos (half_pos hr)]; exact half_lt_self hr)).1
  have hu := (he (r/2) (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)).2
  have hp := mul_pos (E.pos i) (half_pos hr)
  exact ⟨by linarith,by linarith⟩

include hx in
theorem boundary {x : Plane d} (h : x ∈ frontier (body T)) :
    ∃ i, E.angle i x = 0 ∨ E.angle i x = Real.pi := by
  by_contra! hn
  have hc : x ∈ body T := (compact_body T).isClosed.closure_eq ▸ h.1
  apply h.2
  rw [mem_interior_iff_mem_nhds,hx]
  change ∀ᶠ y in 𝓝 x, ∀ i, E.angle i y ∈ Icc 0 Real.pi
  apply eventually_all.mpr
  intro i
  obtain ⟨hl,hu⟩ := E.angles hx hc i
  exact (E.angle_cont i).continuousAt.eventually
    (Icc_mem_nhds (lt_of_le_of_ne hl (Ne.symm (hn i).1)) (lt_of_le_of_ne hu (hn i).2))

include hx in
theorem vanishes (k : Fin d → ℤ) {x : Plane d} (h : x ∈ frontier (body T)) :
    E.atom k x = 0 := by
  obtain ⟨i,hi⟩ := E.boundary hx h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with hi|hi
  · rw [hi,mul_zero,Real.sin_zero]
  rw [hi,Real.sin_int_mul_pi]

include hx in
theorem positive {x : Plane d} (h : x ∈ interior (body T)) :
    0 < E.atom (fun _ => 1) x := by
  apply Finset.prod_pos
  intro i _
  rw [Int.cast_one,one_mul]
  exact Real.sin_pos_of_mem_Ioo (E.strict hx h i)

#print axioms vanishes
#print axioms positive

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
