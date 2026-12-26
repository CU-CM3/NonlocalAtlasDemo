module

public import NonLocalLib.Application.F5ContinueLifting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial growth from the dyadic slabs

Compare two successive directions by lifting a tangential test point
from the larger slab into the smaller ball. Summing the tilt errors costs
a geometric series with ratio 2^α. No orientation of the normals is fixed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open Set Filter Topology Metric
open NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace Pointwise Classical

variable {n l : ℕ} {s α a b r M : ℝ} {E : Set (Space n)} {e f x : Space n}
local notation "X" => Space n

def height (e : X) (α : ℝ) (k : ℕ) (x : X) := ⟪e,x⟫ / amplitude α k

def ratio (α : ℝ) := (2:ℝ)^α

def tilt (α : ℝ) := 2*(1+2*ratio α)/(ratio α-1)

theorem ratio_gt (ha : 0 < α) : 1 < ratio α := Real.one_lt_rpow (by norm_num) ha

theorem tilt_pos (ha : 0 < α) : 0 < tilt α := by
  have h := ratio_gt ha
  exact div_pos (by linarith) (sub_pos.mpr h)

theorem tilt_formula (ha : 0 < α) : tilt α * (ratio α - 1) = 2*(1+2*ratio α) :=
  div_mul_cancel₀ _ (sub_pos.mpr (ratio_gt ha)).ne'

theorem scale_ratio (l : ℕ) (α : ℝ) :
    ((2:ℝ)^l)^(1+α) = 2^l * (ratio α)^l := by
  rw [Real.rpow_add (by positivity),Real.rpow_one,ratio,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (l:ℝ)]

theorem consecutive (he : slab E e r a) (hf : slab E f (2*r) b)
    (hc : CrossesCaps E f (2*r) b) (hr : 0 < r) (hb : b < r/4)
    (hm : 0 < M) (hx : ‖x‖ ≤ M) :
    |⟪e,x⟫| ≤ |⟪f,x⟫| + (2*M/r) * (a+b) := by
  let t := r/(2*M)
  have ht : 0 < t := by unfold t; positivity
  let y := t • shadow f x
  have hp : ⟪f,y⟫ = 0 := by simp [y,real_inner_smul_right,perpendicular hf.1]
  have hy : ‖y‖ ≤ r/2 := by
    rw [show y = t • shadow f x from rfl,norm_smul,Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left ((shadow_bound hf.1 x).trans hx) ht.le).trans_eq ?_
    unfold t
    field_simp
  have hh : |⟪f,y⟫| + b < r/4 * |⟪f,f⟫| := by
    simpa [hp,real_inner_self_eq_norm_sq,hf.1] using hb
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := along hc hf.1 y (by positivity) (by linarith) hh
  have h₄ : |⟪e,f⟫| ≤ 1 := by simpa [he.1,hf.1] using abs_real_inner_le_norm e f
  have h₅ : |⟪e,y⟫| ≤ a+b := by
    rw [← shadow_fixed hp,← h₁,shadow,inner_sub_right,real_inner_smul_right]
    refine (abs_sub _ _).trans (add_le_add (he.2 z hz (by linarith)) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₄).trans (hf.2 z hz h₃)
  have h₆ : |⟪e,shadow f x⟫| ≤ 2*M/r*(a+b) := by
    unfold y at h₅
    rw [real_inner_smul_right,abs_mul,abs_of_pos ht] at h₅
    rwa [show 2*M/r = t⁻¹ by simp [t],le_inv_mul_iff₀ ht]
  have h₇ : ⟪e,x⟫ = ⟪f,x⟫ * ⟪e,f⟫ + ⟪e,shadow f x⟫ := by
    rw [shadow,inner_sub_right,real_inner_smul_right]
    ring
  rw [h₇]
  refine (abs_add_le _ _).trans (add_le_add ?_ h₆)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h₄

theorem sum_step (ha : 0 < α) (l : ℕ) (t M : ℝ) :
    (2*M/(2:ℝ)^l) * (t*((2:ℝ)^l)^(1+α) + t*((2:ℝ)^(l+1))^(1+α)) +
      t*M*tilt α*((ratio α)^l-1) = t*M*tilt α*((ratio α)^(l+1)-1) := by
  rw [scale_ratio,scale_ratio,pow_succ,pow_succ]
  calc
    _ = t*M*(ratio α)^l*(2*(1+2*ratio α)) + t*M*tilt α*((ratio α)^l-1) := by
      field_simp
    _ = _ := by rw [← tilt_formula ha]; ring

variable {A : ℕ → Set (Space n)} {k : ℕ → ℕ} {v : ℕ → Space n}
variable [NeZero n]

theorem accumulated (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (hk : Tendsto k atTop atTop) (hm : ∀ j, Rescaled (A j) s α (k j))
    (hv : ∀ j, slab (A j) (v j) 1 (amplitude α (k j))) (hM : 0 < M) (l : ℕ) :
    ∀ᶠ j in atTop, ∃ f, slab (A j) f (2^l) (amplitude α (k j) * ((2:ℝ)^l)^(1+α)) ∧
      ∀ x, ‖x‖ ≤ M → |⟪v j,x⟫| ≤ |⟪f,x⟫| +
        amplitude α (k j)*M*tilt α*((ratio α)^l-1) := by
  induction l with
  | zero =>
    exact Eventually.of_forall fun j => ⟨v j,by simpa using hv j,by simp⟩
  | succ l ih =>
    let w := fun j => amplitude α (k j) * ((2:ℝ)^(l+1))^(1+α)
    have h₀ : Tendsto w atTop (𝓝 0) := by
      simpa [w] using ((amp_vanish ha).comp hk).mul_const (((2:ℝ)^(l+1))^(1+α))
    filter_upwards [ih,cross_eventually hs hs' hm h₀,
      h₀.eventually (gt_mem_nhds (by positivity : (0:ℝ)<2^l/4))] with j hj hc hsmall
    obtain ⟨e,he,he'⟩ := hj
    obtain ⟨f,hf⟩ := (hm j).bounds (l+1)
    refine ⟨f,hf,fun x hx => ?_⟩
    have hf' := hc f _ (one_le_pow₀ (by norm_num)) hf
    have hh : slab (A j) f (2*2^l) (w j) := by rw [← pow_succ']; exact hf
    have hi := consecutive he hh (by rw [← pow_succ']; exact hf') (by positivity) hsmall hM hx
    refine (he' _ hx).trans ((add_le_add hi le_rfl).trans_eq ?_)
    rw [add_assoc]
    exact congrArg _ (sum_step ha l _ _)

theorem bound_dyadic (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (hk : Tendsto k atTop atTop) (hm : ∀ j, Rescaled (A j) s α (k j))
    (hv : ∀ j, slab (A j) (v j) 1 (amplitude α (k j))) (l : ℕ) :
    ∀ᶠ j in atTop, ∀ x ∈ edge (A j), ‖x‖ < 2^l →
      |height (v j) α (k j) x| ≤ (1+tilt α) * ((2:ℝ)^l)^(1+α) := by
  filter_upwards [accumulated hs hs' ha hk hm hv (by positivity : (0:ℝ)<2^l) l] with j hj
  obtain ⟨f,hf,hh⟩ := hj
  intro x hx hr
  rw [height,abs_div,abs_of_pos (amp_pos α _),div_le_iff₀ (amp_pos α _)]
  refine (hh _ hr.le).trans ((add_le_add (hf.2 x hx hr) le_rfl).trans ?_)
  rw [scale_ratio]
  have ht := mul_nonneg (mul_nonneg (amp_pos α (k j)).le (by positivity : (0:ℝ)≤2^l))
    (tilt_pos ha).le
  linarith only [ht]

#print axioms bound_dyadic
theorem choose_radius (x : ℝ) :
    ∃ l : ℕ, x+1 < (2:ℝ)^l ∧ (2:ℝ)^l ≤ 4 * max 1 x := by
  have h := pow_unbounded_of_one_lt (x+1) (by norm_num : (1:ℝ)<2)
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  generalize hl : Nat.find h = l
  cases l with
  | zero => rw [pow_zero]; linarith [le_max_left (1:ℝ) x]
  | succ l =>
    have hb : (2:ℝ)^l ≤ x+1 := le_of_not_gt (Nat.find_min h (show l < Nat.find h by omega))
    rw [pow_succ]
    linarith [le_max_left (1:ℝ) x, le_max_right (1:ℝ) x]

def Growth (α : ℝ) (u : X → ℝ) :=
  ∃ C > (0:ℝ), ∀ x, |u x| ≤ C * (1+‖x‖^(1+α))

omit [NeZero n] in
theorem growth_of_dyadic (ha : 0 < α) {u : X → ℝ}
    (h : ∀ l : ℕ, ∀ x, ‖x‖+1 < 2^l → |u x| ≤ (1+tilt α) * ((2:ℝ)^l)^(1+α)) :
    Growth α u := by
  have ht := tilt_pos ha
  refine ⟨(1+tilt α)*4^(1+α),by positivity,fun x => ?_⟩
  obtain ⟨l,hl,hb⟩ := choose_radius ‖x‖
  refine (h l x hl).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Real.rpow_le_rpow (by positivity) hb (by positivity : (0:ℝ)≤1+α)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 1 ‖x‖ with hh|hh
  · rw [max_eq_right hh]; exact le_add_of_nonneg_left zero_le_one
  rw [max_eq_left hh,Real.one_rpow]
  exact le_add_of_nonneg_right (by positivity)


end NonLocalLib.Application.F5.Blowup
