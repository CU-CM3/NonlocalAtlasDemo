module

public import NonLocalLib.Application.H7SideDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separate the opposite endpoint singularities by complementary coordinates

The coordinate multiplier on the primal problem is x, while on the transpose it is 1−x.
Only their commutator with the form remains after Galerkin orthogonality.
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
variable {P : Response a i V} {D : Response a.flip i V} {C : ℝ}

def Commutator (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (i : X →ₗ[ℝ] H) (m : X →ₗ[ℝ] X)
    (B : ℝ) : Prop :=
  ∀ u v, |a (m u) v - a u (m v)| ≤ B * (‖i u‖ * ‖v‖ + ‖u‖ * ‖i v‖)

theorem split_bound (K : Bounds a i B) (L : Accuracy P m R W)
    (J : Accuracy D (LinearMap.id-m) R W) (hm : Commutator a i m B)
    (hw : 0 ≤ W) (f g : H) :
    |⟪i (P.err f),g⟫| ≤
      B * ((1+B^2)*W*‖f‖) * ‖D.err g‖ + B * ‖P.err f‖ * ((1+B^2)*W*‖g‖) +
      B * (‖i (P.err f)‖ * ‖D.err g‖ + ‖P.err f‖ * ‖i (D.err g)‖) := by
  let u := P.err f
  let v := D.err g
  have hb := K.nonneg
  obtain ⟨p,hp,ep⟩ := P.weighted K L hw f
  obtain ⟨q,hq,eq⟩ := D.weighted K.flip J hw g
  let x := m u-p
  let y := v-m v-q
  have he : a u v = a x v + a u y - (a (m u) v - a u (m v)) := by
    have h₁ : a p v = 0 := D.orthogonal g hp
    have h₂ : a u q = 0 := P.orthogonal f hq
    unfold x y
    rw [map_sub,LinearMap.sub_apply,h₁,map_sub,h₂,
      map_sub]
    ring
  rw [P.paired D,he]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    (hm u v))
  · exact (K.upper x v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ep hb) (norm_nonneg _))
  exact (K.upper u y).trans (mul_le_mul_of_nonneg_left eq (by positivity))

end NonLocalLib.Application.H7.OneSided
