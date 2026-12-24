module

public import NonLocalLib.Application.S12InterpolationPairLocal
public import NonLocalLib.Application.S12InterpolationCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Integrating RK stencils without lower-order bounds

The raw gradient row is integrable at each center.
The projected row splits into that term and the row
of the RK correction, which uses its bounded Hessian.
These local estimates permit the finite stencil exchange
even for unbounded first and second derivatives.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ : ℝ}

theorem projected_integrable (m : Mesh h Hmax) (q : SymmetricBonds ν δ)
    (d : Jet u B) (hb : 0 ≤ B) (j : ι) (x : ι → ℝ) :
    Integrable (gradRow j (RK h u) x) ν := by
  have e := error_second m (smooth d.smooth) hb d.fourth
  have c := (RK_measurable h u).sub d.smooth.continuous.measurable
  have hc := C0_nonneg ι
  have a := e.local_grad (by positivity) q c j x
  have b := q.grad_integrable d.smooth (by norm_num) j x
  have k : gradRow j (RK h u) x = gradRow j (RK h u-u) x + gradRow j u x := by
    funext s
    simp only [gradRow,inc,Pi.sub_apply,Pi.add_apply]
    ring
  rw [k]
  exact a.add b

theorem exchange_at (m : Mesh h Hmax) (j : ι)
    (p : ∀ y, Integrable (gradRow j u y) ν) (x : ι → ℝ) :
    Integrable (fun s => s j * RK h (inc s u) x) ν ∧
    RK h (gradOp ν j u) x = ∫ s, s j * RK h (inc s u) x ∂ν := by
  let f (k : ι → ℤ) (s : ι → ℝ) := shape h k x * gradRow j u (lattice h k) s
  have finite (k : ι → ℤ) (_ : k ∈ rectangle h x) : Integrable (f k) ν :=
    (p _).const_mul _
  have e : (fun s => s j * RK h (inc s u) x) =
      fun s => ∑ k ∈ rectangle h x, f k s := by
    funext s
    rw [RK_finite m,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold f gradRow
    ring
  rw [e,RK_finite m,integral_finsetSum _ finite]
  constructor
  · exact integrable_finsetSum _ finite
  apply Finset.sum_congr rfl
  intro k _
  exact (integral_const_mul _ _).symm

theorem projected_difference_at (m : Mesh h Hmax) (q : SymmetricBonds ν δ)
    (d : Jet u B) (hb : 0 ≤ B) (j : ι) (x : ι → ℝ) :
    Integrable (fun s => s j * rowError h s u x) ν ∧
    dilationError ν h j u x = ∫ s, s j * rowError h s u x ∂ν := by
  obtain ⟨l,e⟩ := exchange_at m j (projected_integrable m q d hb j) x
  have t := q.grad_integrable d.smooth (by norm_num) j x
  have g : (fun s => s j * rowError h s u x) =
      fun s => s j * RK h (inc s (RK h u)) x - gradRow j u x s := by
    funext s
    rw [rowError,Pi.sub_apply,mul_sub,gradRow]
  rw [g,dilationError,Pi.sub_apply,e,integral_sub l t]
  exact ⟨l.sub t,rfl⟩

theorem projected_lip_at (m : Mesh h Hmax) (q : SymmetricBonds ν δ)
    (d : Jet u B) (hb : 0 ≤ B) (j : ι) :
    Lip (dilationError ν h j u) (5*dim ι^3*(C0 ι*B*Hmax^2)) := by
  have hd := dim_nonneg ι
  have hc := C0_nonneg ι
  intro x y
  obtain ⟨iy,ey⟩ := projected_difference_at m q d hb j y
  obtain ⟨ix,ex⟩ := projected_difference_at m q d hb j x
  rw [ey,ex,← integral_sub iy ix]
  have e (s : ι → ℝ) :
      |s j * rowError h s u y - s j * rowError h s u x| ≤
        5*dim ι^2*(C0 ι*B*Hmax^2)*‖y-x‖*‖s‖^2 := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul (coordinate_bound s j) (row_bound m (smooth d.smooth) hb d.fourth s x y)
      (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  exact (q.toMoment.estimate (iy.sub ix) e (by positivity)).trans_eq (by ring)

#print axioms projected_lip_at

end NonLocalLib.Application.S12.Interpolation
