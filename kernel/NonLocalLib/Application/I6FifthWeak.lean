module

public import NonLocalLib.Kernel.BondWeak
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed value and trace constraints under an H¹ energy bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {G H E : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → G} {r : ℕ → ℝ} {R : ℝ} {x : H} {y : E}

theorem read_cluster (P : G →L[ℝ] H) {v : G}
    (hc : ∀ w : G, ∀ t : ℝ, Tendsto (fun n => ⟪u n,w⟫) atTop (𝓝 t) → ⟪v,w⟫ = t)
    (hx : Tendsto (fun n => P (u n)) atTop (𝓝 x)) : P v = x := by
  apply ext_inner_right ℝ
  intro w
  rw [← P.adjoint_inner_right]
  apply hc
  simp_rw [P.adjoint_inner_right]
  exact hx.inner tendsto_const_nhds

theorem realize_pair (P : G →L[ℝ] H) (Q : G →L[ℝ] E) (bound : ∀ n, ‖u n‖^2 ≤ r n)
    (hr : Tendsto r atTop (𝓝 R)) (hx : Tendsto (fun n => P (u n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => Q (u n)) atTop (𝓝 y)) {M : ℝ} (hm : R < M) :
    ∃ v : G, P v = x ∧ Q v = y ∧ ‖v‖^2 ≤ M := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hm))
  have he (n : ℕ) : ‖u (n+k)‖ ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le ((bound _).trans (hk _ (Nat.le_add_left _ _)).le)
  obtain ⟨v,hv,hc⟩ := NonLocalLib.Kernel.BondScale.realize he
  have hp : 0 ≤ M := (sq_nonneg _).trans ((bound _).trans (hk k le_rfl).le)
  have ht : Tendsto (fun n : ℕ => n + k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
  exact ⟨v,read_cluster P hc (hx.comp ht),read_cluster Q hc (hy.comp ht),
    (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (Real.sq_sqrt hp)⟩

theorem pair_limit (P : G →L[ℝ] H) (Q : G →L[ℝ] E) (inj : Function.Injective P)
    (bound : ∀ n, ‖u n‖^2 ≤ r n) (hr : Tendsto r atTop (𝓝 R))
    (hx : Tendsto (fun n => P (u n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => Q (u n)) atTop (𝓝 y)) :
    ∃ v : G, P v = x ∧ Q v = y ∧ ‖v‖^2 ≤ R := by
  obtain ⟨v,hv,hw,_⟩ := realize_pair P Q bound hr hx hy (lt_add_one R)
  refine ⟨v,hv,hw,?_⟩
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  obtain ⟨z,hz,_,hle⟩ := realize_pair P Q bound hr hx hy hc
  rw [inj (hz.trans hv.symm)] at hle
  exact hc'.not_ge hle

#print axioms pair_limit

end NonLocalLib.Application.I6.Graded.Fifth
