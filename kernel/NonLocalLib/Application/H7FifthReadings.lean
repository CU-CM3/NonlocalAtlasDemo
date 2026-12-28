module

public import NonLocalLib.Application.H7FifthReflect
public import NonLocalLib.Application.H7FifthTranspose

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Both exact physical readings of the interval and their endpoint traces
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}
namespace Interval
namespace Physical


theorem mirror_one : ∀ᵐ x ∂Slide.segment, mirror unit x = 1 := by
  filter_upwards [mirror_value unit,reflection_preserves.quasiMeasurePreserving.ae unit_value]
    with x hx he
  exact hx.trans he

theorem mirror_coordinate (v : Pivot) : ∀ᵐ x ∂Slide.segment,
    mirror (complement v) x = x * mirror v x := by
  filter_upwards [mirror_value (complement v),mirror_value v,
    reflection_preserves.quasiMeasurePreserving.ae (complement_value v)] with x hx hv he
  rw [hx,hv]
  exact he.trans (by rw [sub_sub_cancel])

variable {j : X →ₗ[ℝ] Pivot} (D : Direction j m) (D' : Direction j m')

def reader (hl : D.S = forward) (hr : D'.S = backward) (hc : D.x = coord) :
    Reading D D' unit where
  J := LinearIsometryEquiv.refl ℝ _
  one := unit_value
  coord v := by rw [hc]; exact coord_value v
  forward _ ht v := by rw [hl]; exact value_left ht.1 v
  backward _ ht v := by rw [hr]; exact value_right ht.1 v

def reverseReader (hl : D.S = forward) (hr : D'.S = backward) (hc : D'.x = complement) :
    Reading D' D unit where
  J := mirror
  one := mirror_one
  coord v := by rw [hc]; exact mirror_coordinate v
  forward t ht v := by
    rw [hr]
    change ∀ᵐ x ∂Slide.segment, mirror (move (-t) v) x = if t < x then mirror v (x-t) else 0
    rw [mirror_move,neg_neg]
    exact value_left ht.1 _
  backward t ht v := by
    rw [hl]
    change ∀ᵐ x ∂Slide.segment, x+t ≤ 1 → mirror (move t v) x = mirror v (x+t)
    rw [mirror_move]
    exact value_right ht.1 _

def baseDirection (S : Slide Pivot) (x : Pivot →L[ℝ] Pivot)
    (hb : ∀ v, ‖x v‖ ≤ ‖v‖)
    (ht : ∀ t, 0 ≤ t → ∀ v, S.move t (x v) = x (S.move t v) - t • S.move t v) :
    Direction (0 : ℝ →ₗ[ℝ] Pivot) (0 : ℝ →ₗ[ℝ] ℝ) where
  S := S
  d := 0
  x := x
  bound := hb
  coord := by simp
  product := by simp
  translate := ht
  deriv u t _ := by
    simpa using (hasDerivAt_const t (0:Pivot))

def baseL := baseDirection forward coord prod_short (fun t _ => translate t)
def baseR := baseDirection backward complement complement_short (fun t _ => translate' t)

theorem complement_identity (v : Pivot) :
    forward.potential 1 v + backward.potential 1 v = ⟪v,unit⟫ • unit :=
  (reader baseL baseR rfl rfl rfl).complement paired v

theorem mean_identity (v : Pivot) : ⟪forward.potential 1 v + coord v,unit⟫ = ⟪v,unit⟫ := by
  have h : forward.potential 1 unit = coord unit := by
    apply Lp.ext
    have hh : ∀ᵐ x ∂Slide.segment, forward.potential 1 unit x = x^(1:ℝ)/1 :=
      (reader baseL baseR rfl rfl rfl).read_constant one_pos
    filter_upwards [hh,coord_value unit,unit_value] with x hx hy he
    rw [hx,hy,he,Real.rpow_one,div_one,mul_one]
  have hp := complement_identity unit
  have hu : ‖unit‖ = 1 := (reader baseL baseR rfl rfl rfl).unit_norm
  rw [h,real_inner_self_eq_norm_sq,hu,one_pow,one_smul] at hp
  have hq : backward.potential 1 unit = complement unit := eq_sub_of_add_eq' hp
  rw [inner_add_left,forward.pairing paired one_pos,hq,add_comm,horizontal]

#print axioms complement_identity
#print axioms mean_identity

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
