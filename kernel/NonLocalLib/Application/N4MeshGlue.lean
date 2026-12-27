module

public import NonLocalLib.Application.N4MeshGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pass from a pointwise local slope to a uniform Lipschitz bound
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


theorem global_slope (hl : ∀ x, ∀ᶠ y in 𝓝 x, |u x-u y| ≤ C*dist x y) :
    Continuous u ∧ ∀ x y, |u x-u y| ≤ C*dist x y := by
  have hu : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
    have ht : Tendsto (fun y => C*dist x y) (𝓝 x) (𝓝 0) := by
      simpa using (((continuous_const (y := x)).dist continuous_id).tendsto x).const_mul C
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
    filter_upwards [hl x] with y hy
    rwa [dist_comm,Real.dist_eq]
  refine ⟨hu,?_⟩
  intro x y
  let q := fun t : ℝ => x+t • (y-x)
  have hq : Continuous q := by unfold q;fun_prop
  let A := {t : ℝ | |u x-u (q t)| ≤ C*t*dist x y}
  have hA : IsClosed A := isClosed_le
    ((continuous_const.sub (hu.comp hq)).abs) (by fun_prop)
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 ∩ A := by simp [A,q]
  obtain ⟨t,⟨⟨ht,h1⟩,ha⟩,hm⟩ := (isCompact_Icc.inter_right hA).exists_isMaxOn
    ⟨0,hz⟩ continuousOn_id
  change |u x-u (q t)| ≤ C*t*dist x y at ha
  rcases h1.eq_or_lt with rfl|hl'
  · simpa [q] using ha
  have near : ∀ᶠ s in 𝓝[>] t, |u (q t)-u (q s)| ≤ C*dist (q t) (q s) :=
    ((hq.tendsto t).mono_left nhdsWithin_le_nhds).eventually (hl (q t))
  obtain ⟨s,⟨hs,hs'⟩,hn⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT hl') near).exists
  have hd : dist (q t) (q s) = (s-t)*dist x y := by
    unfold q
    rw [dist_comm,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hs.le),dist_comm,dist_eq_norm]
  rw [hd] at hn
  have hb : s ∈ A := by
    change |u x-u (q s)| ≤ C*s*dist x y
    exact (abs_sub_le _ (u (q t)) _).trans (by linarith only [ha,hn])
  exact (hs.not_ge (hm (a := s) ⟨⟨ht.trans hs.le,hs'⟩,hb⟩)).elim

end NonLocalLib.Application.N4.Conforming
