module
public import NonLocalLib.Application.P18Copy
public import NonLocalLib.Application.P19SectionTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The repeated scalar field admits a deformation measure carried by the actual scalar jumps
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19.IntegralGeometry
open NonLocalLib.Application.P19.BoundedDeformation
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x n : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ} {c : ℝ≥0∞}

variable {B : Basis (Fin 2) ℝ (Body 2)}

theorem planar_trace (ho : IsOpen D) (hi : IntegrableOn u D)
    (hs : BasisData D (fun x => duplicate (u x)) B) :
    ∃ (R : RecordedTraces (genuineJump D u) u)
      (H : Deformation 1 D (fun x => duplicate (u x))),
        H.carrier = genuineJump D u ∧ H.normal = R.N ∧
        H.jump = fun x => duplicate (R.pos x) - duplicate (R.neg x) := by
  have hd : 2 = 1+1 := rfl
  have hd' : finrank ℝ (Body 2) = 1+1 := by simp [Body]
  obtain ⟨R,hR⟩ := genuine_geometry hd' ho hi
  let T : TraceCarrier 1 D (fun y => duplicate (u y)) :=
    ⟨genuineJump D u,R.N,fun y => duplicate (R.pos y) - duplicate (R.neg y),
      fun _ hx => hx.1,hR,(by rw [duplicate_set ho hi]),
      (duplicate.continuous.measurable.comp R.plus).sub
        (duplicate.continuous.measurable.comp R.minus),fun y hy =>
      ⟨_,_,duplicate_inj.ne (R.data y hy).2.1,
        (R.data y hy).2.2.1.map_on ho hy.1 hi duplicate.lipschitzWith,
        (R.data y hy).2.2.2.map_on ho hy.1 hi duplicate.lipschitzWith,rfl⟩⟩
  have hv := duplicate_int hi
  have hj := basis_lifting hd ho hv hs
  rw [duplicate_set ho hi] at hj
  exact ⟨R,assembled hd ho hv hs T hj (T.matches hd ho hv hs),rfl,rfl,rfl⟩

def diagonalGrad (E : Body 2 → Body 2 →L[ℝ] Body 2) (x : Body 2) :=
  ∑ i, ⟪E x (axes 2 i),axes 2 i⟫ • axes 2 i

theorem diagonal_grad_axis (E : Body 2 → Body 2 →L[ℝ] Body 2) (i : Fin 2) :
    ⟪diagonalGrad E x,axes 2 i⟫ = ⟪E x (axes 2 i),axes 2 i⟫ := by
  simp only [diagonalGrad,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite,
    mul_ite,mul_one,mul_zero]
  simp

theorem diagonal_grad_int (E : Body 2 → Body 2 →L[ℝ] Body 2)
    (h : IntegrableOn E D) : IntegrableOn (diagonalGrad E) D := by
  apply integrable_finsetSum
  intro i _
  have he := (ContinuousLinearMap.apply ℝ (Body 2) (axes 2 i)).integrable_comp h
  exact (Integrable.inner_const (𝕜 := ℝ) he (axes 2 i)).smul_const _

#print axioms planar_trace
#print axioms diagonal_grad_axis
#print axioms diagonal_grad_int

end NonLocalLib.Application.P18.ScalarSections
