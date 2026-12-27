module

public import NonLocalLib.Application.H7SideLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half-cell differences recover every element slope in one of the two directions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid
open NonLocalLib.Kernel.Optimality
open NonLocalLib.Application.I6.Graded.Cylinder

namespace Uniform
variable (G : Uniform ι h) (A : Reading L T e)

theorem half {v : X} (hv : A.J (L.d v) ∈ G.flat) :
    ∀ᵐ x ∂Slide.segment, (h/2)^2 * A.J (L.d v) x^2 ≤ spread (A.J (i v)) (h/2) x := by
  choose b d he using fun j => G.affine A hv j
  have ha := ae_all_iff.mpr he
  have hb := (measurePreserving_add_right (volume : Measure ℝ) (h/2)).quasiMeasurePreserving.ae ha
  have hs := (measurePreserving_sub_right (volume : Measure ℝ) (h/2)).quasiMeasurePreserving.ae ha
  filter_upwards [G.cover,ae_restrict_of_ae ha,ae_restrict_of_ae hb,ae_restrict_of_ae hs]
    with x hx h₀ h₁ h₂
  obtain ⟨j,hj⟩ := hx
  have xe := h₀ j hj
  have wh := (G.C j).width
  have hpos := G.size.1
  rw [xe.2,spread,hop]
  by_cases hc : (G.C j).lo < x-h/2
  · have hz : x-h/2 ∈ (G.C j).set := ⟨hc,by linarith [hj.2]⟩
    apply le_add_of_le_of_nonneg _ (jump_nn _ _ _)
    have hin : x ∈ Ioc (h/2) 1 :=
      ⟨by linarith [(G.C j).first],((G.C j).subset hj).2⟩
    rw [jump,Set.indicator_of_mem hin,xe.1,(h₂ j hz).1]
    exact le_of_eq (by ring)
  have hz : x+h/2 ∈ (G.C j).set := ⟨by linarith [hj.1],by linarith⟩
  have hin : x+h/2 ∈ Ioc (h/2) 1 :=
    ⟨by linarith [((G.C j).subset hj).1],((G.C j).subset hz).2⟩
  apply le_add_of_nonneg_of_le (jump_nn _ _ _) _
  rw [jump,Set.indicator_of_mem hin,add_sub_cancel_right,xe.1,(h₁ j hz).1]
  exact le_of_eq (by ring)

theorem slope {v : X} (hv : A.J (L.d v) ∈ G.flat) :
    h*‖L.d v‖ ≤ 3*‖L.S.move (h/2) (i v)-i v‖ := by
  have ht : h/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [G.size.1],by linarith [G.size.2]⟩
  have hi := integral_mono_ae ((squared _).const_mul _) (spread_int _ ht) (G.half A hv)
  rw [integral_const_mul,← square,A.J.norm_map,spread_cost _ ht] at hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  linarith only [hi,A.jump_le ht (i v),sq_nonneg ‖L.S.move (h/2) (i v)-i v‖]

#print axioms slope

end Uniform

end UnitGrid

end NonLocalLib.Application.H7.OneSided
