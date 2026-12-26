module

public import NonLocalLib.Application.F5ContinueTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical and radial first variations of a stationary graph

Tests are ordinary C¹ functions in the horizontal variables, vanishing
with their gradients on and outside the unit sphere. The radial ambient
field has value ψ(z) times (z − x, v(z) − v(x)). Its projection to the
tangent space accounts for the last term in radialTerm.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Graph
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ} {v u : Space n → ℝ} {g : Space n → Space n}
  {x : Space n} {R a b : ℝ}
local notation "X" => Space n

def Test (ψ : X → ℝ) (D : X → X) :=
  (∀ z, HasFDerivAt ψ (innerSL ℝ (D z)) z) ∧ Continuous D ∧
  ∀ z, 1 ≤ ‖z‖ → ψ z = 0 ∧ D z = 0

def verticalTerm (g D : X → X) (z : X) := ⟪g z,D z⟫ / jac (g z)

def radialTerm (v : X → ℝ) (g : X → X) (x : X) (ψ : X → ℝ) (D : X → X) (z : X) :=
  (n * ψ z + ⟪z-x,D z⟫) * jac (g z) +
  (v z - v x - ⟪g z,z-x⟫) * verticalTerm g D z

/-- Two families of stationary first variations for a single graph.
The vertical field has only its last component nonzero. The radial
field may be centred at any point of the graph. -/
structure Stationary (v : X → ℝ) (g : X → X) : Prop where
  gradient : ∀ z, HasFDerivAt v (innerSL ℝ (g z)) z
  regular : Continuous g
  vertical : ∀ ψ D, Test ψ D → (∫ z, verticalTerm g D z) = 0
  radial : ∀ x ψ D, Test ψ D → (∫ z, radialTerm v g x ψ D z) = 0

theorem Stationary.cts (h : Stationary v g) : Continuous v :=
  continuous_iff_continuousAt.mpr fun z => (h.gradient z).continuousAt

theorem test_vertical_int {ψ : X → ℝ} {D : X → X}
    (hg : Continuous g) (h : Test ψ D) : Integrable (verticalTerm g D) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (diskSupport (x:=0) (R:=1) ?_)
  · exact (hg.inner (𝕜:=ℝ) h.2.1).div (jac_cont.comp hg) (fun z => (jac_pos (g z)).ne')
  intro z hz
  rw [sub_zero] at hz
  simp [verticalTerm,(h.2.2 z hz).2]

theorem test_radial_int {ψ : X → ℝ} {D : X → X} (x : X)
    (hv : Continuous v) (hg : Continuous g) (h : Test ψ D) :
    Integrable (radialTerm v g x ψ D) := by
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun z => (h.1 z).continuousAt
  have cD := h.2.1
  have cv : Continuous (verticalTerm g D) :=
    (hg.inner (𝕜:=ℝ) cD).div (jac_cont.comp hg) (fun z => (jac_pos (g z)).ne')
  have cj : Continuous (fun z => jac (g z)) := jac_cont.comp hg
  refine Continuous.integrable_of_hasCompactSupport ?_ (diskSupport (x:=0) (R:=1) ?_)
  · unfold radialTerm; fun_prop
  intro z hz
  rw [sub_zero] at hz
  simp [radialTerm,verticalTerm,(h.2.2 z hz).1,(h.2.2 z hz).2]

theorem sq_pos_part (t : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · rw [max_eq_right ht.le,mul_zero]
    refine (hasDerivAt_const t ((0:ℝ)^2)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    rw [max_eq_right (le_of_lt hs)]
  · subst t
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    filter_upwards [gt_mem_nhds hε] with s hs
    have h : s < ε := hs
    by_cases hz : s ≤ 0
    · simp [max_eq_right hz]
      positivity
    have h₀ : 0 ≤ s := le_of_not_ge hz
    simp only [zero_add,max_self,mul_zero,smul_zero,sub_zero,max_eq_left h₀,
      zero_pow (by decide : 2 ≠ 0),Real.norm_of_nonneg h₀,Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq s).trans_le (mul_le_mul_of_nonneg_right h.le h₀)
  rw [max_eq_left ht.le]
  have hd : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by simpa using hasDerivAt_pow 2 t
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [max_eq_left (le_of_lt hs)]

theorem cube_pos_part (t : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ 3) (3 * max t 0 ^ 2) t := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · rw [max_eq_right ht.le,zero_pow (by decide : 2 ≠ 0),mul_zero]
    refine (hasDerivAt_const t ((0:ℝ)^3)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    rw [max_eq_right (le_of_lt hs)]
  · subst t
    have h := (sq_pos_part 0).mul (hasDerivAt_id' (0:ℝ))
    have eq : (fun s : ℝ => max s 0 ^ 3) = (fun s : ℝ => max s 0 ^ 2) * (fun s => s) := by
      funext s
      by_cases hs : s ≤ 0
      · simp [max_eq_right hs]
      simp [max_eq_left (le_of_not_ge hs),pow_succ]
    rw [eq]
    simpa using h
  rw [max_eq_left ht.le]
  have hd : HasDerivAt (fun s : ℝ => s^3) (3*t^2) t := by simpa using hasDerivAt_pow 3 t
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [max_eq_left (le_of_lt hs)]

def span (v : X → ℝ) (g : X → X) (x z : X) := (z-x) + (v z-v x) • g z

theorem gap_deriv (x z : X) (hd : HasFDerivAt v (innerSL ℝ (g z)) z) :
    HasFDerivAt (gap v x) (innerSL ℝ ((2:ℝ) • span v g x z)) z := by
  have h := ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const x).norm_sq.add ((hd.sub_const (v x)).pow 2)
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro y
  simp [span]
  ring

def dWeight (v : X → ℝ) (g : X → X) (x : X) (R : ℝ) (z : X) :=
  (-4 * cap R (gap v x z)) • span v g x z

theorem weight_deriv (x z : X) (R : ℝ) (hd : HasFDerivAt v (innerSL ℝ (g z)) z) :
    HasFDerivAt (weight v x R) (innerSL ℝ (dWeight v g x R z)) z := by
  have h := (sq_pos_part _).comp_hasFDerivAt z ((gap_deriv x z hd).const_sub (R^2))
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro y
  simp [dWeight,cap]
  ring

theorem beyond {x z : X} (h : ‖x‖ + R ≤ 1) (hz : 1 ≤ ‖z‖) : R ≤ ‖z-x‖ := by
  linarith [norm_sub_norm_le z x]

theorem weight_test (x : X) (hr : 0 ≤ R) (h : ‖x‖ + R ≤ 1)
    (hd : ∀ z, HasFDerivAt v (innerSL ℝ (g z)) z) (hg : Continuous g) :
    Test (weight v x R) (dWeight v g x R) := by
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  refine ⟨fun z => weight_deriv x z R (hd z),?_,?_⟩
  · unfold dWeight cap gap span; fun_prop
  intro z hz
  simp [weight,dWeight,cap_cut v x z hr (beyond h hz)]

def cube (v : X → ℝ) (x : X) (R : ℝ) (z : X) := cap R (gap v x z) ^ 3
def dCube (v : X → ℝ) (g : X → X) (x : X) (R : ℝ) (z : X) :=
  (-6 * weight v x R z) • span v g x z

theorem cube_test (x : X) (hr : 0 ≤ R) (h : ‖x‖ + R ≤ 1)
    (hs : Stationary v g) :
    Test (cube v x R) (dCube v g x R) := by
  have hv := hs.cts
  have hg := hs.regular
  refine ⟨?_,?_,?_⟩
  · intro z
    have h := (cube_pos_part _).comp_hasFDerivAt z ((gap_deriv x z (hs.gradient z)).const_sub (R^2))
    convert h using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro y
    simp [dCube,weight,cap]
    ring
  · unfold dCube weight cap gap span; fun_prop
  intro z hz
  simp [cube,dCube,weight,cap_cut v x z hr (beyond h hz)]

def affine (v : X → ℝ) (a b : ℝ) (z : X) := a + b * v z

def dProduct (u : X → ℝ) (g : X → X) (ψ : X → ℝ) (D : X → X) (z : X) :=
  u z • D z + ψ z • g z

theorem product_test {ψ : X → ℝ} {D : X → X}
    (hd : ∀ z, HasFDerivAt u (innerSL ℝ (g z)) z) (hg : Continuous g)
    (h : Test ψ D) : Test (u * ψ) (dProduct u g ψ D) := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hψ : Continuous ψ := continuous_iff_continuousAt.mpr fun z => (h.1 z).continuousAt
  have hD := h.2.1
  refine ⟨?_,?_,?_⟩
  · intro z
    convert (hd z).mul (h.1 z) using 1
    simp [dProduct]
  · unfold dProduct; fun_prop
  intro z hz
  simp [dProduct,(h.2.2 z hz).1,(h.2.2 z hz).2]

theorem affine_test {ψ : X → ℝ} {D : X → X}
    (hs : Stationary v g) (a b : ℝ) (h : Test ψ D) :
    Test (affine v a b * ψ) (dProduct (affine v a b) (fun z => b • g z) ψ D) := by
  have hg := hs.regular
  refine product_test ?_ (by fun_prop) h
  intro z
  have hd := ((hs.gradient z).const_mul b).const_add a
  unfold affine
  simpa using hd

/-- Integrand for the derivative with respect to the radius. -/
def radialRate (v u : X → ℝ) (x : X) (R : ℝ) (z : X) :=
  4 * R * cap R (gap v x z) * u z

/-- The normal remainder is a nonnegative multiple of the square
of the displacement along the normal to the graph. -/
private theorem first_variation_calc (R d Q G L b c m f J : ℝ)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hp : 0 < J) (hJ : J^2 = 1+G)
    (he : c = R^2 - (Q + d^2)) :
    (m+4) * (c^2 * (f * J)) ≤
      R * (4*R*c*(f*J)) +
      ((m*(f*c^2) + (f*(-4*c)*(Q+d*L)+c^2*(b*L)))*J +
        (d-L) * ((f*(-4*c)*(L+d*G)+c^2*(b*G))/J)) +
      b / 6 * ((-6*c^2)*(L+d*G)/J) := by
  have eq : G = J^2 - 1 := by linarith
  rw [eq]
  have h : 0 ≤ 4*c*f*(d-L)^2/J := by positivity
  calc
    _ ≤ (m+4) * (c^2 * (f * J)) + 4*c*f*(d-L)^2/J := le_add_of_nonneg_right h
    _ = _ := by
      rw [he]
      field_simp
      ring

theorem first_variation_bound (v : X → ℝ) (g : X → X) (x z : X) (R a b : ℝ)
    (hn : gap v x z < R^2 → 0 ≤ affine v a b z) :
    ((n:ℝ)+4) * (weight v x R z * (affine v a b z * jac (g z))) ≤
      R * radialRate v (fun y => affine v a b y * jac (g y)) x R z +
      radialTerm v g x (affine v a b * weight v x R)
        (dProduct (affine v a b) (fun y => b • g y) (weight v x R) (dWeight v g x R)) z +
      b / 6 * verticalTerm g (dCube v g x R) z := by
  by_cases h : gap v x z < R^2
  · have he : cap R (gap v x z) = R^2 - (‖z-x‖^2 + (v z-v x)^2) :=
      max_eq_left (sub_nonneg.mpr h.le)
    have e := first_variation_calc R (v z-v x) (‖z-x‖^2) (‖g z‖^2) ⟪g z,z-x⟫ b
      (cap R (gap v x z)) n (affine v a b z) (jac (g z)) (cap_nn _ _) (hn h)
      (jac_pos _) (jac_sq _) he
    simp only [radialRate,radialTerm,verticalTerm,dProduct,dWeight,dCube,weight,span,
      Pi.mul_apply,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_comm (g z) (z-x)]
    convert e using 1
    ring
  simp [radialRate,radialTerm,verticalTerm,dProduct,dWeight,dCube,weight,cap_vanish (le_of_not_gt h)]

end NonLocalLib.Application.F5.Graph
