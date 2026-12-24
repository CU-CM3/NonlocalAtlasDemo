module

public import NonLocalLib.Application.S12InterpolationTrialGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Comparing nodal arrays with displacement errors

The numerical displacement is the interpolated coefficient
field, without an additional projection. The coefficient
difference has zero exterior samples, so its reconstruction
equals the all-grid interpolant of the difference.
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

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

def errorDensity (h : ι → ℝ) (U V : Displacement ι) (x : ι → ℝ) :=
  ∑ i, (U i x - RK h (V i) x)^2

def solutionError (h : ι → ℝ) (Ω : Set (ι → ℝ)) (U V : Displacement ι) :=
  Real.sqrt (∫ x in Ω, errorDensity h U V x)

omit [DecidableEq ι] in
theorem grid_density_nonneg (h : ι → ℝ) (Ω : Set (ι → ℝ)) (W : Displacement ι)
    (x : ι → ℝ) : 0 ≤ squaredField h Ω W x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem array_integrable (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (z : InteriorArray h Ω W) :
    Integrable (squaredField h Ω W) := by
  obtain ⟨A,ha,p⟩ := interior_coefficients m bounded z
  have e (i : ι) : reconstruct h Ω (W i) =
      reconstruct h (Ω ∩ Set.range (lattice h)) (W i) := by
    apply RK_same
    intro k
    simp [indicator]
  have b : ∀ i, ∀ x ∈ Ω ∩ Set.range (lattice h), |W i x| ≤ A := by
    rintro i _ ⟨_,k,rfl⟩
    exact p i k
  have a := (reconstruction_L2 (Ω := Ω ∩ Set.range (lattice h)) (W := W) m le hp (fun x hx => bounded x hx.1) b ha).1
  unfold squaredField
  simp only [e]
  exact a

theorem value_estimate (m : Mesh h Hmax) (d : Jet u B) (b : Order2 u M)
    (hm : 0 ≤ M) (x : ι → ℝ) : |u x - RK h u x| ≤ C0 ι*M*Hmax^2 := by
  have r := tensor_value m (smooth d.smooth) hm b (axes ι)
  rw [tensor_RK m.pos] at r
  rw [abs_sub_comm]
  simpa only [C0,dim,constant,axes,Finset.length_toList,Finset.card_univ,Pi.sub_apply] using r x

theorem field_control (m : Mesh h Hmax) (z : InteriorArray h Ω (U-V))
    (d : ∀ j, Jet (U j) B) (b : ∀ j, Order2 (U j) M)
    (hm : 0 ≤ M) (x : ι → ℝ) :
    errorDensity h U V x ≤ 2*(dim ι*(C0 ι*M*Hmax^2)^2) + 2*squaredField h Ω (U-V) x := by
  let C := C0 ι*M*Hmax^2
  let w (i : ι) := reconstruct h Ω ((U-V) i) x
  have a (i : ι) : (U i x - RK h (V i) x)^2 ≤ 2*C^2 + 2*(w i)^2 := by
    have p := value_estimate m (d i) (b i) hm x
    have e : (U i x - RK h (U i) x)^2 ≤ C^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) p _
    have g : U i x - RK h (V i) x = (U i x - RK h (U i) x) + w i := by
      unfold w
      rw [interior_reconstruction z,Pi.sub_apply,RK_sub m,Pi.sub_apply]
      ring
    rw [g]
    nlinarith only [e,sq_nonneg ((U i x - RK h (U i) x) - w i)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i)).trans_eq ?_
  rw [Finset.sum_add_distrib]
  simp [dim,C,squaredField,w,Finset.mul_sum]
  ring

#print axioms field_control

end NonLocalLib.Application.S12.Interpolation
