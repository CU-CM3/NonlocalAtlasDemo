module

public import NonLocalLib.Application.F5ContinueClassicalTest
public import NonLocalLib.Application.F5Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, Theorem 6.5. The two quadratic touching inequalities

We use the quadratic graphs in the paper's explanation on p. 15, with
an arbitrary direction and any symmetric tangential Hessian. We also
prove both signed-distance inequalities for every ambient quadratic
test whose gradient at contact has unit norm.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Density (Boundary)
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {E Ω : Set (Space n)} {x y e : Space n}
  {T : Space n →L[ℝ] Space n} {b : OrthonormalBasis (Fin n) ℝ (Space n)}
local notation "X" => Space n

theorem boundary_frontier (hx : Boundary x E) : x ∈ frontier E := by
  rw [frontier_eq_closure_inter_closure]
  constructor
  · rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨y,hy,hh⟩ := nonempty_of_measure_ne_zero (hx r hr).1.ne'
    exact ⟨y,hy,by rw [dist_comm]; exact hh⟩
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨y,hy,hh⟩ := nonempty_of_measure_ne_zero (hx r hr).2.ne'
  exact ⟨y,hy,by rw [dist_comm]; exact hh⟩

theorem flip (E : Set X) (y : X) : signedDistance Eᶜ y = -signedDistance E y := by
  by_cases hy : y ∈ E <;> simp [signedDistance,hy,frontier_compl]

theorem opposite (x e y : X) (T : X →L[ℝ] X) :
    test x (-e) (-T) y = -test x e T y := by
  change ⟪-e,y-x⟫ + (1/2:ℝ) * ⟪-T (y-x),y-x⟫ = _
  rw [inner_neg_left,inner_neg_left,test]
  ring

theorem opposite_sym (hT : Sym T) : Sym (-T) := by
  intro y z
  change ⟪-T y,z⟫ = ⟪y,-T z⟫
  rw [inner_neg_left,inner_neg_right,hT]

theorem opposite_tr (b : OrthonormalBasis (Fin n) ℝ X) (T : X →L[ℝ] X) :
    tr b (-T) = -tr b T := by
  have h (y : X) : (-T) y = -T y := rfl
  simp [tr,h,inner_neg_right]

theorem outside_sign (h : y ∉ E) : 0 ≤ signedDistance E y := by
  rw [signedDistance,ite_eq_right h]
  exact infDist_nonneg

theorem signed_lower (hx : Boundary x E) (y : X) : -dist y x ≤ signedDistance E y := by
  by_cases hy : y ∈ E
  · rw [signedDistance,ite_eq_left hy]
    exact neg_le_neg (infDist_le_dist_of_mem (boundary_frontier hx))
  exact (neg_nonpos.mpr dist_nonneg).trans (outside_sign hy)

theorem normal_sign (hx : Boundary x E) (hu : ‖e‖=1)
    (h : ∀ᶠ y in 𝓝 x, signedDistance E y ≤ test x e T y) :
    0 ≤ ⟪e,T e⟫ := by
  have ht : Tendsto (fun t : ℝ => x + (-t) • e) (𝓝[>] 0) (𝓝 x) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.neg.smul_const e).const_add x
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,h₁,h₂⟩ := (hp.and (ht.eventually h)).exists
  have hh := (signed_lower hx _).trans h₂
  rw [dist_eq_norm,test,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos h₁,hu,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,map_smul,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm e (T e)] at hh
  exact nonneg_of_mul_nonneg_right (by linarith only [hh]) (sq_pos_of_pos h₁)

theorem signed_upper_test (he : MeasurableSet E) (hm : Minimal b Ω E)
    (hx : Boundary x E) (ho : Ω ∈ 𝓝 x) (hu : ‖e‖=1) (hT : Sym T)
    (h : ∀ᶠ y in 𝓝 x, signedDistance E y ≤ test x e T y) : 0 ≤ tr b T := by
  have hh := bend he hm (fun _ hr => (hx _ hr).2) ho hu hT
    (h.mono fun y hy hy' => (outside_sign hy').trans hy)
  exact (sub_nonneg.mp hh).trans' (normal_sign hx hu h)

theorem complement_boundary (hx : Boundary x E) : Boundary x Eᶜ := by
  intro r hr
  simpa using (hx _ hr).symm

-- claim: F5-t6-5@2
/-- Classical local minimality implies both inequalities for an
oriented touching quadratic graph. In these coordinates the graph is
the zero set of ⟪e,y-x⟫ + ⟪T(y-x),y-x⟫/2 and its height has Laplacian
−tr T. The two alternatives specify which side of the graph is in E.
There is no graphicality or regularity hypothesis on the boundary. -/
theorem touching_graphs (he : MeasurableSet E) (hm : Minimal b Ω E)
    (hx : Boundary x E) (ho : Ω ∈ 𝓝 x) (hu : ‖e‖=1) (hT : Sym T) (ht : T e = 0) :
    ((∀ᶠ y in 𝓝 x, test x e T y < 0 → y ∈ E) → 0 ≤ tr b T) ∧
    ((∀ᶠ y in 𝓝 x, 0 < test x e T y → y ∉ E) → tr b T ≤ 0) := by
  constructor
  · intro h
    have hh := bend he hm (fun _ hr => (hx _ hr).2) ho hu hT
      (h.mono fun _ hy hy' => le_of_not_gt (fun h' => hy' (hy h')))
    simpa [tangential,ht] using hh
  intro h
  have hu' : ‖-e‖ = 1 := by simpa using hu
  have ht' : (-T) (-e) = 0 := by change -T (-e) = 0; simp [ht]
  have hh := bend he.compl (hm.compl he) (x:=x)
    (fun _ hr => ((complement_boundary hx) _ hr).2) ho hu' (opposite_sym hT) (by
      filter_upwards [h] with y hy
      intro hh
      rw [opposite,neg_nonneg]
      exact le_of_not_gt fun h' => hh (hy h'))
  simpa [tangential,ht',opposite_tr] using hh

-- claim: F5-t6-5@2
/-- The signed-distance version allows a nonzero normal second derivative.
For these tests the linear part is any unit vector. -/
theorem signed_tests (he : MeasurableSet E) (hm : Minimal b Ω E)
    (hx : Boundary x E) (ho : Ω ∈ 𝓝 x) (hu : ‖e‖=1) (hT : Sym T) :
    signedDistance E x = 0 ∧
    ((∀ᶠ y in 𝓝 x, signedDistance E y ≤ test x e T y) → 0 ≤ tr b T) ∧
    ((∀ᶠ y in 𝓝 x, test x e T y ≤ signedDistance E y) → tr b T ≤ 0) := by
  refine ⟨distanceZero E (boundary_frontier hx),signed_upper_test he hm hx ho hu hT,?_⟩
  intro h
  have hu' : ‖-e‖=1 := by simpa using hu
  have hh := signed_upper_test he.compl (hm.compl he) (complement_boundary hx) ho hu'
    (opposite_sym hT) (by
      filter_upwards [h] with y hy
      rw [flip,opposite]
      exact neg_le_neg hy)
  simpa [opposite_tr] using hh

#print axioms touching_graphs
#print axioms signed_tests

end NonLocalLib.Application.F5.ClassicalArea
