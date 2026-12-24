module

public import NonLocalLib.Application.I7
public import NonLocalLib.Kernel.CellBox
public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.Linarith

public section

open MeasureTheory NonLocalLib.Kernel.Variational NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace

/-!
# I7 · Optimal source with a nonzero background load

Use the zero-exterior Hilbert space of (7) in its norm from (8). D is
the normalized weighted difference in (8), an isometry by that norm
definition. J restricts to the domain in L². The source cost below
retains the two factors of one half in (1).
-/

namespace NonLocalLib.Application.I7.Source

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "H" => Lp ℝ 2 μ

private theorem clipping (p z : H) {a b α : ℝ} (hab : a ≤ b) (hα : 0 < α)
    (hz : z ∈ box μ a b) :
    (∀ v ∈ box μ a b, 0 ≤ ⟪p + α • z, v - z⟫) ↔
      ∀ᵐ x ∂μ, z x = min b (max a (-p x / α)) := by
  let c := fun x => min b (max a (-p x / α))
  have hc : MemLp c 2 μ := by
    have hm : MemLp (fun x => -p x / α) 2 μ := by
      simpa only [div_eq_mul_inv, mul_comm α⁻¹, Pi.neg_apply] using (Lp.memLp p).neg.const_mul α⁻¹
    exact (memLp_const b).inf ((memLp_const a).sup hm)
  have hclip : ∃ q ∈ box μ a b, ∀ᵐ x ∂μ, q x = c x := by
    refine ⟨hc.toLp c, ?_, hc.coeFn_toLp⟩
    filter_upwards [hc.coeFn_toLp] with x hx
    rw [hx]
    exact ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  have prod (v : H) : (fun x => ⟪(p + α • z : H) x, (v - z : H) x⟫) =ᵐ[μ]
      (fun x => (p x + α * z x) * (v x - z x)) := by
    filter_upwards [Lp.coeFn_add p (α • z), Lp.coeFn_smul α z, Lp.coeFn_sub v z]
      with x hx hy ht
    simp only [hx, hy, ht, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Real.inner_apply]
  exact (pointwiseRule (fun v : H => (v : X → ℝ)) z p hα hab (box_convex μ a b) hz
    (fun _ h => h) hclip
    (fun v _ => (L2.integrable_inner (𝕜 := ℝ) (p + α • z) (v - z)).congr (prod v))
    (fun v _ => (L2.inner_def _ _).trans (integral_congr_ae (prod v)))).1

-- claim: I7-result-2@1
/-- Theorem 2 and (14)–(18), p. 6. Construct both state and adjoint
for every control. The background load f remains in the state equation.
Optimality is equivalent to the global inequality, and the latter to
the almost everywhere projection formula on the L² box. -/
theorem characterization (D : E →ₗᵢ[ℝ] Lp ℝ 2 ν) (J : E →L[ℝ] H)
    (f : StrongDual ℝ E) (target : H) {a b α : ℝ} (hab : a < b) (hα : 0 < α) :
    ∃ U P : H → E,
      (∀ z v, (∫ y, ⟪D (U z) y, D v y⟫ ∂ν) = f v + ⟪z, J v⟫) ∧
      (∀ z v, (∫ y, ⟪D v y, D (P z) y⟫ ∂ν) = ⟪J (U z) - target, J v⟫) ∧
      ∀ z ∈ box μ a b,
        (IsMinOn (fun w => ‖J (U w) - target‖ ^ 2 / 2 + α / 2 * ‖w‖ ^ 2) (box μ a b) z ↔
          ∀ v ∈ box μ a b, 0 ≤ ⟪J (P z) + α • z, v - z⟫) ∧
        ((∀ v ∈ box μ a b, 0 ≤ ⟪J (P z) + α • z, v - z⟫) ↔
          ∀ᵐ x ∂μ, z x = min b (max a (-J (P z) x / α))) := by
  let B := (pivotLoad D.toContinuousLinearMap).comp D.toContinuousLinearMap
  have form (x y : E) : B x y = ⟪x, y⟫ := D.inner_map_map x y
  have symm (x y : E) : B x y = B y x := by rw [form, form, real_inner_comm]
  have hc : IsCoercive B := by
    refine ⟨1, one_pos, fun v => ?_⟩
    rw [form, real_inner_self_eq_norm_sq, one_mul, sq]
  let U := fun z => solve B hc (f + pivotLoad J z)
  let P := fun z => solve B hc (pivotLoad J (J (U z) - target))
  have pair (x y : E) : (∫ p, ⟪D x p, D y p⟫ ∂ν) = B x y := (L2.inner_def _ _).symm
  have adj (z : H) (v : E) : B v (P z) = ⟪J (U z) - target, J v⟫ :=
    (symm _ _).trans (pivotSolution_apply J B hc _ _)
  refine ⟨U, P, fun z v => (pair _ _).trans (solve_apply B hc (f + pivotLoad J z) v),
    fun z v => (pair _ _).trans (adj z v), fun z hz =>
      ⟨?_, clipping (J (P z)) z hab.le hα hz⟩⟩
  let S := pivotSolution J B hc
  let d := target - J (solve B hc f)
  have shift (w : H) : S w - d = J (U w) - target := by
    change J (solve B hc (pivotLoad J w)) - (target - J (solve B hc f)) =
      J (solve B hc (f + pivotLoad J w)) - target
    rw [map_add, map_add]
    abel
  have opt : IsMinOn (fun w => ‖J (U w) - target‖ ^ 2 / 2 + α / 2 * ‖w‖ ^ 2)
      (box μ a b) z ↔ IsMinOn (cost S d α) (box μ a b) z := by
    rw [isMinOn_iff, isMinOn_iff]
    refine forall_congr' fun w => forall_congr' fun _ => ?_
    unfold cost
    rw [shift w, shift z]
    constructor <;> intro h <;> linarith
  rw [opt, minimum_iff S d α (box_closed μ a b) (box_convex μ a b) hα hz]
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  have repr (v : H) : ⟪J (U z) - target, S v⟫ = ⟪J (P z), v⟫ :=
    (adj z (solve B hc (pivotLoad J v))).symm.trans
      ((pivotSolution_apply J B hc v (P z)).trans (real_inner_comm _ _))
  rw [shift, repr, inner_add_left, real_inner_smul_left]

#print axioms characterization

end NonLocalLib.Application.I7.Source
