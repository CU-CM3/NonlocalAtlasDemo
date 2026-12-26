module

public import NonLocalLib.Application.F5ContinueCrossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Horizontal projection and comparison of changing normals

An inner slab with separated caps supplies boundary points over a base
disk. These points bound the tangential component of any larger normal.
This permits vertical lifting, even when the larger slab has a different
direction.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s α a b r R d : ℝ} {E : Set (Space n)} {e f x : Space n}
local notation "X" => Space n

def shadow (e x : X) := x - ⟪e,x⟫ • e

theorem perpendicular (he : ‖e‖ = 1) (x : X) : ⟪e,shadow e x⟫ = 0 := by
  rw [shadow,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  ring

theorem unchanged (he : ‖e‖ = 1) (x : X) (t : ℝ) :
    shadow e (x + t • e) = shadow e x := by
  rw [shadow,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,shadow]
  module

theorem shadow_fixed (h : ⟪e,x⟫ = 0) : shadow e x = x := by simp [shadow,h]

theorem shadow_bound (he : ‖e‖ = 1) (x : X) : ‖shadow e x‖ ≤ ‖x‖ := by
  have h : ‖shadow e x‖ ^ 2 = ‖x‖^2 - ⟪e,x⟫^2 := by
    rw [shadow,norm_sub_sq_real,real_inner_smul_right,real_inner_comm x e,
      norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  nlinarith [norm_nonneg x,sq_nonneg ⟪e,x⟫]

theorem shadow_diff (he : ‖e‖ = 1) (x y : X) :
    dist (shadow e x) (shadow e y) ≤ dist x y := by
  have h : shadow e x - shadow e y = shadow e (x-y) := by
    simp only [shadow,inner_sub_right,sub_smul]
    abel
  rw [dist_eq_norm,dist_eq_norm,h]
  exact shadow_bound he _

theorem along (h : CrossesCaps E f R b) (he : ‖e‖ = 1) (x : X)
    (hd : 0 ≤ d) (hx : ‖x‖+d < R) (hh : |⟪f,x⟫| + b < d*|⟪f,e⟫|) :
    ∃ z ∈ edge E, shadow e z = shadow e x ∧ ‖z‖ ≤ ‖x‖+d ∧ ‖z‖ < R := by
  let w := fun t : ℝ => x + t • e
  let S := w '' Icc (-d) d
  have hw : Continuous w := by unfold w; fun_prop
  have hc : IsPreconnected S := isPreconnected_Icc.image w hw.continuousOn
  have hnorm : ∀ z ∈ S, ‖z‖ ≤ ‖x‖+d := by
    rintro _ ⟨t,ht,rfl⟩
    refine (norm_add_le x (t • e)).trans (add_le_add le_rfl ?_)
    rw [norm_smul,he,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr ht
  have hl : w (-d) ∈ S := mem_image_of_mem _ (left_mem_Icc.mpr (neg_le_self hd))
  have hr : w d ∈ S := mem_image_of_mem _ (right_mem_Icc.mpr (neg_le_self hd))
  have h₁ : w (-d) ∈ ball (0:X) R := mem_ball_zero_iff.mpr ((hnorm _ hl).trans_lt hx)
  have h₂ : w d ∈ ball (0:X) R := mem_ball_zero_iff.mpr ((hnorm _ hr).trans_lt hx)
  have h₃ (t) : ⟪f,w t⟫ = ⟪f,x⟫ + t*⟪f,e⟫ := by unfold w; rw [inner_add_right,real_inner_smul_right]
  have h₄ : (S ∩ edge E).Nonempty := by
    rcases le_total 0 ⟪f,e⟫ with hp|hp
    · rw [abs_of_nonneg hp] at hh
      exact h S hc ⟨_,hr,h₂,by change b < ⟪f,w d⟫; rw [h₃]; linarith [neg_le_abs ⟪f,x⟫]⟩
        ⟨_,hl,h₁,by change ⟪f,w (-d)⟫ < -b; rw [h₃]; linarith [le_abs_self ⟪f,x⟫]⟩
    rw [abs_of_nonpos hp] at hh
    exact h S hc ⟨_,hl,h₁,by change b < ⟪f,w (-d)⟫; rw [h₃]; linarith [neg_le_abs ⟪f,x⟫]⟩
      ⟨_,hr,h₂,by change ⟪f,w d⟫ < -b; rw [h₃]; linarith [le_abs_self ⟪f,x⟫]⟩
  obtain ⟨z,hz,hb⟩ := h₄
  refine ⟨z,hb,?_,hnorm z hz,(hnorm z hz).trans_lt hx⟩
  obtain ⟨t,_,rfl⟩ := hz
  exact unchanged he _ _

theorem unit_lift (h : CrossesCaps E e 1 a) (he : ‖e‖ = 1)
    (ha : a < 1/4) (hx : ‖x‖ ≤ 1/2) (hp : ⟪e,x⟫ = 0) :
    ∃ z ∈ edge E, shadow e z = x ∧ ‖z‖ < 1 := by
  have hh : |⟪e,x⟫| + a < (1/4:ℝ)*|⟪e,e⟫| := by
    simpa [hp,real_inner_self_eq_norm_sq,he] using ha
  obtain ⟨z,hz,h₁,_,h₂⟩ := along h he x (by norm_num) (by linarith) hh
  exact ⟨z,hz,h₁.trans (shadow_fixed hp),h₂⟩

theorem tangent_component (h : CrossesCaps E e 1 a) (he : slab E e 1 a)
    (hf : slab E f R b) (hr : 1 ≤ R) (ha : a < 1/4)
    (hx : ‖x‖ ≤ 1/2) (hp : ⟪e,x⟫ = 0) :
    |⟪f,x⟫| ≤ b + a := by
  obtain ⟨z,hz,h₁,h₂⟩ := unit_lift h he.1 ha hx hp
  rw [← h₁,shadow,inner_sub_right,real_inner_smul_right]
  refine (abs_sub _ _).trans (add_le_add (hf.2 z hz (h₂.trans_le hr)) ?_)
  rw [abs_mul]
  have hh := abs_real_inner_le_norm f e
  rw [hf.1,he.1,mul_one] at hh
  exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans (he.2 z hz h₂)

theorem compare_component (h : CrossesCaps E e 1 a) (he : slab E e 1 a)
    (hf : slab E f R b) (hr : 1 ≤ R) (ha : a < 1/4) {M : ℝ}
    (hm : 0 < M) (hx : ‖x‖ ≤ M) :
    |⟪f,shadow e x⟫| ≤ 2*M*(b+a) := by
  let y := (2*M)⁻¹ • shadow e x
  have hp : ⟪e,y⟫ = 0 := by simp [y,real_inner_smul_right,perpendicular he.1]
  have hy : ‖y‖ ≤ 1/2 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    linarith [(shadow_bound he.1 x).trans hx]
  have h' := tangent_component h he hf hr ha hy hp
  unfold y at h'
  rwa [real_inner_smul_right,abs_mul,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)] at h'

theorem axes_close (h : CrossesCaps E e 1 a) (he : slab E e 1 a)
    (hf : slab E f R b) (hr : 1 ≤ R) (ha : a < 1/4) :
    1 - 2*(b+a) ≤ |⟪f,e⟫| := by
  have hs := compare_component h he hf hr ha one_pos hf.1.le
  have h₀ : ⟪f,shadow e f⟫ = 1-⟪f,e⟫^2 := by
    rw [shadow,inner_sub_right,real_inner_smul_right,real_inner_comm f e,
      real_inner_self_eq_norm_sq,hf.1]
    ring
  have hh := abs_real_inner_le_norm f e
  rw [hf.1,he.1,mul_one] at hh
  rw [h₀,← sq_abs] at hs
  nlinarith [abs_nonneg ⟪f,e⟫,le_abs_self (1-|⟪f,e⟫|^2)]

def Covers (E : Set X) (e : X) (M : ℝ) :=
  ∀ x, ‖x‖ ≤ M → ∃ z ∈ edge E, shadow e z = shadow e x ∧ ‖z‖ ≤ ‖x‖+1

theorem larger_lift (h : CrossesCaps E e 1 a) (he : slab E e 1 a)
    (hf : slab E f R b) (h' : CrossesCaps E f R b)
    {M : ℝ} (hm : 0 < M) (hr : M+1 < R) (ha : a < 1/4)
    (hw : 2*M*(b+a)+b < 1 - 2*(b+a)) :
    Covers E e M := by
  intro x hx
  have hr' : 1 ≤ R := by linarith
  have hv := compare_component h he hf hr' ha hm hx
  have hc := axes_close h he hf hr' ha
  have hi : |⟪f,shadow e x⟫| + b < 1 * |⟪f,e⟫| := by linarith
  obtain ⟨z,hz,h₁,h₂,_⟩ := along h' he.1 (shadow e x) zero_le_one
    (by linarith [shadow_bound he.1 x]) hi
  exact ⟨z,hz,h₁.trans (shadow_fixed (perpendicular he.1 x)),
    h₂.trans (add_le_add_left (shadow_bound he.1 x) 1)⟩

variable [NeZero n]

theorem lift_eventually (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    {A : ℕ → Set X} {k : ℕ → ℕ} {v : ℕ → X}
    (hk : Tendsto k atTop atTop) (hm : ∀ j, Rescaled (A j) s α (k j))
    (hv : ∀ j, slab (A j) (v j) 1 (amplitude α (k j))) :
    ∀ M > (0:ℝ), ∀ᶠ j in atTop, Covers (A j) (v j) M := by
  intro M hM
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (M+1) (by norm_num : (1:ℝ) < 2)
  let a := fun j => amplitude α (k j)
  let b := fun j => a j * ((2:ℝ)^l)^(1+α)
  have h₁ : Tendsto a atTop (𝓝 0) := (amp_vanish ha).comp hk
  have h₂ : Tendsto b atTop (𝓝 0) := by simpa [b] using h₁.mul_const (((2:ℝ)^l)^(1+α))
  have small : ∀ᶠ j in atTop, 2*M*(b j+a j)+b j < 1-2*(b j+a j) := by
    have h := (((h₂.add h₁).const_mul (2*M)).add h₂).add ((h₂.add h₁).const_mul 2)
    simp only [add_zero,mul_zero] at h
    exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hj => lt_sub_iff_add_lt.mpr hj
  filter_upwards [cross_eventually hs hs' hm h₁,cross_eventually hs hs' hm h₂,
    h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),small] with j hj₁ hj₂ hj₃ hj₄
  obtain ⟨f,hf⟩ := (hm j).bounds l
  have hR : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  exact larger_lift (hj₁ _ _ le_rfl (hv j)) (hv j) hf (hj₂ _ _ hR hf) hM hl hj₃ hj₄

#print axioms lift_eventually

end NonLocalLib.Application.F5.Blowup
