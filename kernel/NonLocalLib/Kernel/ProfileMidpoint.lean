module

public import NonLocalLib.Kernel.RayleighFlow
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The midpoint identity for a symmetric autonomous flow

A decreasing squared norm on one orbit suffices for strong convergence
of that orbit. No spectral gap or compactness of the generator is used.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E →L[ℝ] E} {u v : ℝ → E}

def Symmetric (D : E →L[ℝ] E) := ∀ x y, ⟪D x,y⟫ = ⟪x,D y⟫

def Orbit (D : E →L[ℝ] E) (u : ℝ → E) := ∀ t, HasDerivAt u (D (u t)) t

theorem reflection (hs : Symmetric D) (hu : Orbit D u) (hv : Orbit D v)
    (T s t : ℝ) : ⟪u s,v (T-s)⟫ = ⟪u t,v (T-t)⟫ := by
  let g (x : ℝ) := ⟪u x,v (T-x)⟫
  have hd (x) : HasDerivAt g 0 x := by
    have hx : HasDerivAt (fun r => v (T-r)) (-(D (v (T-x)))) x := by
      simpa only [Function.comp_def,neg_smul,one_smul] using
        (hv (T-x)).scomp x ((hasDerivAt_id' x).const_sub T)
    have h := (hu x).inner ℝ hx
    rw [hs,inner_neg_right,neg_add_cancel] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) s t

theorem midpoint (hs : Symmetric D) (hu : Orbit D u) (s t : ℝ) :
    ⟪u s,u t⟫ = ‖u ((s+t)/2)‖ ^ 2 := by
  have h := reflection hs hu hu (s+t) s ((s+t)/2)
  rwa [add_sub_cancel_left,show s+t-(s+t)/2 = (s+t)/2 by ring,
    real_inner_self_eq_norm_sq] at h

theorem decreasing (hu : Orbit D u) (h : ∀ t, 0 ≤ t → ⟪u t,D (u t)⟫ ≤ 0) :
    AntitoneOn (fun t => ‖u t‖ ^ 2) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun t _ => (hu t).norm_sq.continuousAt.continuousWithinAt
  · exact fun t _ => (hu t).norm_sq.differentiableAt.differentiableWithinAt
  intro t ht
  rw [(hu t).norm_sq.deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (h t (interior_subset ht))

theorem cauchy (hs : Symmetric D) (hu : Orbit D u)
    (h : ∀ t, 0 ≤ t → ⟪u t,D (u t)⟫ ≤ 0) : Cauchy (map u atTop) := by
  let f (s : ℝ) := ‖u s‖ ^ 2
  let L := sInf (f '' Ici 0)
  have hl : BddBelow (f '' Ici 0) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,_,rfl⟩
    exact sq_nonneg _
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨_,⟨T,hT,rfl⟩,ht⟩ := exists_lt_of_csInf_lt
    ((nonempty_Ici : (Ici (0:ℝ)).Nonempty).image f) (show sInf (f '' Ici 0) < L+ε^2/2 from
      lt_add_of_pos_right _ (by positivity))
  refine ⟨u '' Ici T,mem_map.mpr (mem_of_superset (Ici_mem_atTop T) (subset_preimage_image _ _)),?_⟩
  rintro _ ⟨s,hs',rfl⟩ _ ⟨t,ht',rfl⟩
  have h₁ : f s ≤ f T := decreasing hu h hT (le_trans hT hs') hs'
  have h₂ : f t ≤ f T := decreasing hu h hT (le_trans hT ht') ht'
  have hm : L ≤ f ((s+t)/2) := csInf_le hl ⟨_,show 0 ≤ (s+t)/2 from
    div_nonneg (add_nonneg (le_trans hT hs') (le_trans hT ht')) (by norm_num),rfl⟩
  change dist (u s) (u t) < ε
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  rw [norm_sub_sq_real,midpoint hs hu]
  unfold f at h₁ h₂ hm ht
  linarith only [h₁,h₂,ht,hm]

end NonLocalLib.Kernel.ProfileFlow
