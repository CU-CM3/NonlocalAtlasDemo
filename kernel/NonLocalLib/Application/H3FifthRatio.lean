module

public import NonLocalLib.Application.H3
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Bounds for noncommuting jump normalizers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℕ → E ≃L[ℝ] E} {n m k L M : ℕ} {C : ℝ}


def ratio (B : ℕ → E ≃L[ℝ] E) (n m : ℕ) : E →L[ℝ] E :=
  (B n).toContinuousLinearMap.comp (B m).symm.toContinuousLinearMap

theorem ratio_value (B : ℕ → E ≃L[ℝ] E) (n m : ℕ) (x : E) :
    ratio B n m (B m x) = B n x := by
  change B n ((B m).symm (B m x)) = B n x
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem ratio_triangle (B : ℕ → E ≃L[ℝ] E) (n m k : ℕ) :
    ‖ratio B n k‖ ≤ ‖ratio B n m‖ * ‖ratio B m k‖ := by
  have he : ratio B n k = (ratio B n m).comp (ratio B m k) := by
    ext x
    exact (ratio_value B n m ((B k).symm x)).symm
  rw [he]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Uniform compact-ratio form of the regular variation input. The
limiting matrix is λ^(-E) in the paper. Only decay along the integers
and uniform convergence on each integer-bounded ratio interval enter. -/
structure Regular (B : ℕ → E ≃L[ℝ] E) (K : ℝ → E →L[ℝ] E) : Prop where
  decay : Tendsto (fun L : ℕ => K L) atTop (𝓝 0)
  continuous : ContinuousOn K (Ici 1)
  compact_bound : ∀ L : ℕ, 2 ≤ L → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∀ n, m ≤ n → n ≤ L*m →
      ‖ratio B n m - K ((n:ℝ)/m)‖ < ε

structure Scale (B : ℕ → E ≃L[ℝ] E) (L M : ℕ) (C : ℝ) : Prop where
  base : 2 ≤ L
  start : 0 < M
  bound : 1 ≤ C
  short : ∀ m ≥ M, ∀ n, m ≤ n → n ≤ L*m → ‖ratio B n m‖ ≤ C
  half : ∀ m ≥ M, ‖ratio B (L*m) m‖ ≤ 1/2

theorem Regular.scale {K : ℝ → E →L[ℝ] E} (h : Regular B K) :
    ∃ L M C, Scale B L M C := by
  obtain ⟨L,hL,hk⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (h.decay.norm.eventually (gt_mem_nhds (show ‖(0 : E →L[ℝ] E)‖ < 1/4 by norm_num)))).exists
  obtain ⟨M,hm⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℕ)).and
    (h.compact_bound L hL (1/4) (by norm_num)))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (1:ℝ)) (b := L)).exists_bound_of_continuousOn
    (h.continuous.mono Icc_subset_Ici_self)
  refine ⟨L,M,max 1 (1+D),hL,(hm M le_rfl).1,le_max_left _ _,?_,?_⟩
  · intro m hM n hn hn'
    have hp : 0 < (m:ℝ) := by exact_mod_cast (hm m hM).1
    have hq : (n:ℝ)/m ∈ Icc (1:ℝ) L := by
      rw [mem_Icc,le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
      exact ⟨by exact_mod_cast hn,by exact_mod_cast hn'⟩
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add (((hm m hM).2 _ hn hn').le.trans (by norm_num : (1:ℝ)/4 ≤ 1))
        (hD _ hq)).trans (le_max_right _ _))
  intro m hM
  have hp : 0 < (m:ℝ) := by exact_mod_cast (hm m hM).1
  have hmn : m ≤ L*m := by simpa using Nat.mul_le_mul_right m (by omega : 1 ≤ L)
  have ha := (hm m hM).2 (L*m) hmn le_rfl
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hp.ne'] at ha
  exact (norm_le_norm_sub_add _ (K L)).trans (by linarith)

#print axioms Regular.scale

end Spatial

end NonLocalLib.Application.H3Fifth
