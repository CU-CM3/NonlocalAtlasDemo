module

public import NonLocalLib.Application.I6GradedOperators
public import NonLocalLib.Application.I6GradedTail
public import NonLocalLib.Kernel.Optimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# I6 · A common truncated reference solution for the two control schemes

The reference optimum in (5.16) and (5.29) can be computed without
approximating the control or the trace. Use a single eigenvector as
desired state, unit penalty and an admissible set containing the
half segment along that vector.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Slab
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Optimality
open Filter Topology Set Mesh Real
open scoped RealInnerProductSpace

variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace H] [CompleteSpace E] {B : Base H F} {s Y : ℝ}

def optimalCoef (m : ℝ) := m / (1 + m^2)
def traceCoef (m : ℝ) := m^2 / (1 + m^2)

theorem half_segment {m : ℝ} (hm : 0 ≤ m) : optimalCoef m ∈ Icc (0:ℝ) (1/2) := by
  refine ⟨div_nonneg hm (by positivity),?_⟩
  rw [optimalCoef,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (m-1)]

theorem on_basis (D : Slab B E s Y) (i : ℕ) :
    state D.J (B.basis i) = value s (B.e i) Y 0 • B.basis i := by
  apply coeff_ext B.basis
  intro j
  rw [state,ContinuousLinearMap.comp_apply,D.coefficient,real_inner_smul_right]
  by_cases e : j = i
  · rw [e]
  rw [B.basis.orthonormal.2 e,mul_zero,mul_zero]

-- claim: I6-t5-10@1
/-- Reference side of (5.15)–(5.16) for one desired mode. The
optimizer is unique even if the admissible set is not convex, as
long as it contains the indicated segment. This does not give
a finite element rate. -/
theorem mode_optimum (D : Slab B E s Y) (i : ℕ) (K : Set H)
    (segment_ok : ∀ a ∈ Icc (0:ℝ) (1/2), a • B.basis i ∈ K) :
    let m := value s (B.e i) Y 0
    let z := optimalCoef m • B.basis i
    let J := NonLocalLib.Kernel.Optimality.cost (state D.J) (B.basis i) 1
    z ∈ K ∧ IsMinOn J K z ∧ (∀ w ∈ K, IsMinOn J K w → w = z) ∧
      state D.J z = traceCoef m • B.basis i := by
  intro m z J
  have h0 : 0 ≤ m := value_nonneg D.order (B.e_pos i) (left_mem_Icc.mpr D.height.le)
  have hz : z ∈ K := segment_ok _ (half_segment h0)
  have eq : state D.J z = traceCoef m • B.basis i := by
    change state D.J (optimalCoef m • B.basis i) = _
    rw [map_smul,on_basis,smul_smul]
    congr 1
    change optimalCoef m * m = traceCoef m
    unfold traceCoef optimalCoef
    ring
  have stat : Stationary (state D.J) (B.basis i) 1 K z := by
    intro w _
    have sym (a b : H) : ⟪state D.J a,b⟫ = ⟪a,state D.J b⟫ := Mesh.symmetric D.J a b
    rw [← sym, map_sub,eq,map_smul,on_basis,inner_sub_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
    change 0 ≤ traceCoef m * (m * ⟪B.basis i, w-z⟫) - m * ⟪B.basis i,w-z⟫ +
      1 * (optimalCoef m * ⟪B.basis i,w-z⟫)
    unfold traceCoef optimalCoef
    exact le_of_eq (by field_simp; ring)
  have gap (w : H) (hw : w ∈ K) : ‖w-z‖^2 ≤ J w - J z := by
    apply le_trans _ (cost_gap _ _ _ stat hw)
    linarith [sq_nonneg ‖state D.J (w-z)‖]
  refine ⟨hz,?_,?_,eq⟩
  · intro w hw
    exact sub_nonneg.mp ((sq_nonneg _).trans (gap w hw))
  intro w hw opt
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h : J w ≤ J z := opt hz
  nlinarith [gap w hw]

omit [CompleteSpace H] in
-- claim: I6-t5-16@1
/-- The coefficient of the continuous truncated optimum in (5.29)
stays positive as the height increases. The bound is independent of
the discretization. Here the desired state is one eigenvector, and
the reference control is the one computed by mode_optimum. -/
theorem trace_floor (B : Base H F) (hs : s ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    ∃ a > 0, ∀ᶠ Y : ℝ in atTop, a ≤ traceCoef (value s (B.e i) Y 0) := by
  let l := 1 / (B.e i)^s
  have pl : 0 < l := one_div_pos.mpr (rpow_pos_of_pos (B.e_pos i) _)
  have e := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_mul_const (show 0 < B.c/2 from half_pos B.pos)))).const_mul (2/(B.c^2)^s)
  rw [mul_zero] at e
  have h : Tendsto (fun Y : ℝ => value s (B.e i) Y 0) atTop (𝓝 l) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ e
    filter_upwards [eventually_ge_atTop (0:ℝ)] with Y hY
    rw [dist_comm,Real.dist_eq]
    simp only [Function.comp_apply,id_eq]
    convert exponential_trace hs B.pos (B.low i) hY using 1
    ring_nf
  have t : Tendsto (fun Y : ℝ => traceCoef (value s (B.e i) Y 0)) atTop (𝓝 (traceCoef l)) :=
    (h.pow 2).div (tendsto_const_nhds.add (h.pow 2)) (by positivity)
  have pos : 0 < traceCoef l := by unfold traceCoef; positivity
  exact ⟨_,half_pos pos,t.eventually (le_mem_nhds (half_lt_self pos))⟩

#print axioms half_segment
#print axioms on_basis
#print axioms mode_optimum
#print axioms trace_floor
end NonLocalLib.Application.I6.Graded.Slab
