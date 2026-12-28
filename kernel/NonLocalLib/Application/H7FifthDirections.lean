module

public import NonLocalLib.Application.H7FifthCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The actual derivative, coordinate multiplication, and their reflected counterpart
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
namespace Axis
variable (G : Axis H) (hs : s ∈ Ioo (0:ℝ) 1)


def updated := G.embed hs + G.x.toLinearMap.comp (G.slope hs)

theorem update_eq (u : G.domain hs) :
    G.updated hs u = G.embed hs u + G.x (G.slope hs u) := rfl

theorem update_zero (u : G.domain hs) : G.updated hs u ∈ G.zeroMean := by
  rw [G.mean_iff,G.update_eq,G.embed_eq,G.mean,G.slope_zero]

def multiply : G.domain hs →ₗ[ℝ] G.domain hs :=
  (G.iso hs).toLinearMap.comp ((G.updated hs).codRestrict G.zeroMean (G.update_zero hs))

theorem product (u : G.domain hs) :
    G.slope hs (G.multiply hs u) = G.embed hs u + G.x (G.slope hs u) :=
  congrArg Subtype.val ((G.iso hs).symm_apply_apply
    ⟨G.updated hs u,G.update_zero hs u⟩)

theorem coord (u : G.domain hs) : G.embed hs (G.multiply hs u) = G.x (G.embed hs u) := by
  rw [G.embed_eq,G.product,G.embed_eq,multiply_primitive G.S G.x G.translate]

def left : Direction (G.embed hs) (G.multiply hs) where
  S := G.S
  d := G.slope hs
  x := G.x
  bound := G.short
  coord := G.coord hs
  product := G.product hs
  translate := G.translate
  deriv u t ht := by rw [G.embed_eq]; exact translate_primitive _ _ ht.1

def right : Direction (G.embed hs) (LinearMap.id-G.multiply hs) where
  S := G.R
  d := -G.slope hs
  x := G.y
  bound := G.short'
  coord u := by rw [LinearMap.sub_apply,LinearMap.id_apply,map_sub,G.coord,G.plus]
  product u := by
    simp only [LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.id_apply,map_sub,G.product,
      G.plus,map_neg]
    abel
  translate := G.translate'
  deriv u t ht := by rw [G.embed_eq']; exact translate_primitive _ _ ht.1

theorem sign (u : G.domain hs) : (G.right hs).d u = - (G.left hs).d u := rfl

theorem norm_eq (u : G.domain hs) : ‖u‖ = ‖(G.left hs).frac hs.2 u‖ := by
  change ‖(u:H)‖ = ‖G.S.potential (1-s) (G.slope hs u)‖
  rw [G.weighted_slope]

#print axioms left
#print axioms right
#print axioms norm_eq

end Axis

end Interval

end NonLocalLib.Application.H7.Fifth
