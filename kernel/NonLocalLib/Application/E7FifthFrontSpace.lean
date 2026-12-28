module

public import NonLocalLib.Application.E7FifthFrontTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Spatial inequalities at a parabolic contact

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
The small positive floor controls both its curvature and its
gradient. The two estimates have different spatial homogeneities.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}
    {v g p h w H ρ σ ℓ m : ℝ} {G : E → ℝ}

def slopeAt (L ρ h σ : ℝ) (e x y : E) :=
  -2*L*h*ρ*⟪e,y⟫ + 2*σ*ρ^2*⟪x,y⟫

theorem slopeAt_bound (hL : 0 < L) (hρ : 0 < ρ) (hh : 0 ≤ h)
    (hσ : 0 < σ) (hw : σ*(1+(ρ*‖x‖)^2) ≤ w)
    (he : ‖e‖ ≤ 1) (y : E) :
    |slopeAt L ρ h σ e x y| ≤ 2*(L*h+w)*(ρ*‖y‖) := by
  have h₁ : |(-2*L*h*ρ)*⟪e,y⟫| ≤ 2*L*h*ρ*‖y‖ := by
    rw [abs_mul,abs_of_nonpos (by
      linarith only [show 0 ≤ 2*L*h*ρ by positivity] : -2*L*h*ρ ≤ 0)]
    linarith only [mul_le_mul_of_nonneg_left (projection he y)
      (by positivity : 0 ≤ 2*L*h*ρ)]
  have h₂ : |(2*σ*ρ^2)*⟪x,y⟫| ≤ w*(ρ*‖y‖) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*σ*ρ^2)]
    have hs : 2*(ρ*‖x‖) ≤ 1+(ρ*‖x‖)^2 := by linarith only [sq_nonneg (ρ*‖x‖-1)]
    linarith only [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y)
      (by positivity : 0 ≤ 2*σ*ρ^2),mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hs hσ.le).trans hw) (by positivity : 0 ≤ ρ*‖y‖)]
  have hw₀ : 0 ≤ w := (by positivity : 0 ≤ σ*(1+(ρ*‖x‖)^2)).trans hw
  unfold slopeAt
  apply (abs_add_le _ _).trans
  linarith only [h₁,h₂,show 0 ≤ w*ρ*‖y‖ by positivity]

theorem spatial_step (hL : 0 < L) (hσ : σ ≤ L) (he : ‖e‖ ≤ 1)
    (heq : u x = parabola L ρ b C e t x + σ*(1+(ρ*‖x‖)^2)+m)
    (hup : ∀ z, u z ≤ parabola L ρ b C e t z + σ*(1+(ρ*‖z‖)^2)+m)
    (y : E) :
    u (x+y)-u x ≤ slopeAt L ρ (ray ρ b C e t x) σ e x y + 2*L*(ρ*‖y‖)^2 := by
  let h := ray ρ b C e t x
  have h₁ : parabola L ρ b C e t (x+y) ≤ L*(h+(-ρ*⟪e,y⟫))^2 := by
    apply mul_le_mul_of_nonneg_left _ hL.le
    unfold h ray
    rw [inner_add_right,show ρ*(b+C*t-(⟪e,x⟫+⟪e,y⟫)) =
      ρ*(b+C*t-⟪e,x⟫)+(-ρ*⟪e,y⟫) by ring]
    exact tangent _ _
  have h₂ : ⟪e,y⟫^2 ≤ ‖y‖^2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact projection he _)
  have h₃ := hup (x+y)
  rw [mul_pow ρ,norm_add_sq_real] at h₃
  rw [heq]
  change _ - (L*h^2+_+m) ≤ slopeAt L ρ h σ e x y + _
  unfold slopeAt
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ L*ρ^2),
    mul_le_mul_of_nonneg_right hσ (sq_nonneg (ρ*‖y‖))]

theorem front_space (hL : 0 < L) (hρ : 0 < ρ) (he : ‖e‖ ≤ 1)
    (hσ : 0 < σ) (hm : 0 ≤ m)
    (h₀ : ∀ y, 0 ≤ u y) (hbound : ∀ y, u y ≤ L) (hg : Gradient u x G)
    (heq : u x = parabola L ρ b C e t x + σ*(1+(ρ*‖x‖)^2)+m)
    (hup : ∀ z, u z ≤ parabola L ρ b C e t z + σ*(1+(ρ*‖z‖)^2)+m) :
    Front L (L*(ray ρ b C e t x)+(σ*(1+(ρ*‖x‖)^2)+m)) ρ u x G := by
  let h := ray ρ b C e t x
  let w := σ*(1+(ρ*‖x‖)^2)+m
  have hσw : σ ≤ w := (pad_nonneg hσ ρ x).trans (le_add_of_nonneg_right hm)
  have hw : 0 ≤ w := hσ.le.trans hσw
  have hv : u x = L*h^2+w := by rw [heq,add_assoc]; rfl
  have hwL : w ≤ L := by linarith only [hv,hbound x,show 0 ≤ L*h^2 by positivity]
  have hh : 0 ≤ h := le_max_right _ _
  have hh' : h ≤ 1 := by
    by_contra! h'
    have ht := mul_lt_mul_of_pos_left (one_lt_pow₀ h' (by norm_num : (2:ℕ) ≠ 0)) hL
    linarith only [hv,hbound x,hw,ht]
  have hi := spatial_step hL (hσw.trans hwL) he heq hup
  let q := slopeAt L ρ h σ e x
  have he' : G = q := by
    apply front_gradient (d:=2*L*ρ^2) hg
    · intro y t
      unfold q slopeAt
      rw [real_inner_smul_right,real_inner_smul_right]
      ring
    intro y
    have hi' : u (x+y)-u x ≤ q y + 2*L*(ρ*‖y‖)^2 := hi _
    linarith only [hi']
  have hn (y : E) : q (-y) = -q y := by
    unfold q slopeAt
    rw [inner_neg_right,inner_neg_right]
    ring
  change Front L (L*h+w) ρ u x G
  rw [he']
  refine ⟨h₀,hbound,?_,?_,slopeAt_bound hL hρ hh hσ
    (le_add_of_nonneg_right hm) he,hi,?_⟩
  · linarith only [hv,mul_le_of_le_one_right (show 0 ≤ L*h by positivity) hh']
  · linarith only [mul_le_of_le_one_right hL.le hh',hwL]
  intro y
  have hy : u (x+ -y)-u x ≤ q (-y) + 2*L*(ρ*‖-y‖)^2 := hi _
  simpa only [hn,norm_neg,sub_eq_add_neg] using hy

#print axioms front_space

end NonLocalLib.Application.E7Fifth
