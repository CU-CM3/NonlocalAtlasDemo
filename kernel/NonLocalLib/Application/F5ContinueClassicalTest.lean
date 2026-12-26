module

public import NonLocalLib.Application.F5ContinueQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, the classical touching inequality from local area minimality

The proof only needs positive exterior volume at the contact. A small
positive quadratic perturbation makes the contact strict on an annulus,
without changing the sign of a putative negative tangential trace.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {E Ω : Set (Space n)} {x y e : Space n}
  {T : Space n →L[ℝ] Space n} {b : OrthonormalBasis (Fin n) ℝ (Space n)}
local notation "X" => Space n

def perturb (T : X →L[ℝ] X) (ε : ℝ) := T + ε • ContinuousLinearMap.id ℝ X

theorem change_test (x e y : X) (T : X →L[ℝ] X) (ε : ℝ) :
    test x e (perturb T ε) y = test x e T y + ε/2 * dist y x ^ 2 := by
  have h (z : X) : perturb T ε z = T z + ε • z := rfl
  rw [test,h,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    test,dist_eq_norm]
  ring

theorem change_trace (b : OrthonormalBasis (Fin n) ℝ X)
    (hu : ‖e‖ = 1) (T : X →L[ℝ] X) (ε : ℝ) :
    tangential b e (perturb T ε) = tangential b e T + ε*((n:ℝ)-1) := by
  have h (z : X) : perturb T ε z = T z + ε • z := rfl
  simp only [tangential,tr,h,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu,b.orthonormal.1,one_pow,mul_one,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem change_sym (h : Sym T) (ε : ℝ) : Sym (perturb T ε) := by
  intro y z
  change ⟪T y + ε • y,z⟫=⟪y,T z + ε • z⟫
  rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h]

theorem strict_bend (he : MeasurableSet E) (hm : Minimal b Ω E)
    (h₀ : ∀ r > (0:ℝ), 0 < volume (Eᶜ ∩ ball x r)) (ho : Ω ∈ 𝓝 x)
    (hu : ‖e‖ = 1) (hT : Sym T)
    {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ᶠ y in 𝓝 x, y ∉ E → ε/2 * dist y x ^ 2 ≤ test x e T y) :
    0 ≤ tangential b e T := by
  by_contra! h
  let c := tangential b e T/2
  have hc : c < 0 := by unfold c; linarith
  have h₁ := grad_near hu x T
  have h₂ := continuous_div b (normal_smooth h₁.self_of_nhds)
  have hh : div b (normal x e T) x < c := by rw [curvature b x hu]; unfold c; linarith
  have hall : ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ grad x e T y ≠ 0 ∧
      div b (normal x e T) y < c ∧ (y ∉ E → ε/2 * dist y x ^ 2 ≤ test x e T y) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Ω from ho).and (h₁.and ((h₂.eventually (gt_mem_nhds hh)).and ht))
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  let χ : ContDiffBump x := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  let t := ε/4 * (R/2)^2
  have hloc (z : X) (hz : z ∈ tsupport χ) : z ∈ closedBall x R := by
    rw [χ.tsupport_eq] at hz
    exact hz
  have hbar : Barrier b Ω E χ (test x e T) (normal x e T) t c := by
    refine ⟨fun z hz => (hsub (hloc z hz)).1,test_smooth _ _ _,
      fun z hz => normal_smooth (hsub (hloc z hz)).2.1,
      fun z hz => (normal_unit (hsub (hloc z hz)).2.1).le,
      fun z _ => steep hT x e z,
      fun z hz => (hsub (hloc z hz)).2.2.1.le,?_⟩
    intro z hz hz' ho'
    have hd : R/2 ≤ dist z x := le_of_not_gt (fun h' => ho' (mem_ball.mpr h'))
    refine lt_of_lt_of_le ?_ ((hsub (hloc z hz)).2.2.2 hz')
    unfold t
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : ε/4 < ε/2)
      (by positivity : 0 < (R/2)^2)) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by positivity)
  exact hbar.impossible he hm h₀ (by simp [test,t]; positivity) hc

theorem bend (he : MeasurableSet E) (hm : Minimal b Ω E)
    (h₀ : ∀ r > (0:ℝ), 0 < volume (Eᶜ ∩ ball x r)) (ho : Ω ∈ 𝓝 x)
    (hu : ‖e‖ = 1) (hT : Sym T) (ht : ∀ᶠ y in 𝓝 x, y ∉ E → 0 ≤ test x e T y) :
    0 ≤ tangential b e T := by
  have hh (ε : ℝ) (hε : 0 < ε) : 0 ≤ tangential b e T + ε*((n:ℝ)-1) := by
    rw [← change_trace b hu]
    refine strict_bend he hm h₀ ho hu (change_sym hT ε) hε ?_
    filter_upwards [ht] with y hy
    intro hy'
    rw [change_test]
    exact le_add_of_nonneg_left (hy hy')
  have h : Tendsto (fun ε => tangential b e T + ε*((n:ℝ)-1)) (𝓝[>] (0:ℝ)) (𝓝 (tangential b e T)) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.mul_const ((n:ℝ)-1)).const_add (tangential b e T)
  exact ge_of_tendsto h (Eventually.mono self_mem_nhdsWithin fun a ha => hh a ha)

#print axioms bend

end NonLocalLib.Application.F5.ClassicalArea
