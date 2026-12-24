module

public import NonLocalLib.Application.S12DualBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# S12 · Discrete norm equivalence for zero-extended cardinal data

Leng et al. (2020), formulas (24)–(25) and the norm following (29).
A local dual spline polynomial detects each coefficient on its own
cell. The upper bound counts at most four overlaps per direction.
Both constants depend only on the number of coordinates.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set MeasureTheory Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [Fintype ι]

theorem interior_expansion {h : ι → ℝ} {Ω : Set (ι → ℝ)}
    (S : Finset (ι → ℤ)) (g : ∀ k, k ∈ S ↔ lattice h k ∈ Ω)
    (u : ScalarMap ι) (x : ι → ℝ) :
    reconstruct h Ω u x = expansion factor h S (fun k => u (lattice h k)) x := by
  unfold reconstruct RK expansion
  rw [tsum_eq_sum (s:=S) (fun k hk => by
    rw [indicator_of_notMem (mt (g k).mpr hk),mul_zero])]
  apply Finset.sum_congr rfl
  intro k hk
  rw [indicator_of_mem ((g k).mp hk)]
  rfl

-- claim: S12-T4.1@2
/-- Grid coefficients control the exact squared L² norm of the spline and
are controlled by it. Both directions hold for arbitrary displacement
values sampled in the observation set and for all positive grid spacings.
This is one ingredient in transferring stability to the spline norm. -/
theorem grid_equivalence (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {h : ι → ℝ} {Hmax R : ℝ} {Ω : Set (ι → ℝ)}, Mesh h Hmax →
      (∀ x ∈ Ω, ‖x‖ ≤ R) → ∀ (S : Finset (ι → ℤ)), (∀ k, k ∈ S ↔ lattice h k ∈ Ω) →
      ∀ U : Displacement ι,
      c * (∏ i, h i) * (∑ k ∈ S, ∑ i, (U i (lattice h k))^2) ≤ (gridNorm h Ω U)^2 ∧
      (gridNorm h Ω U)^2 ≤ C * (∏ i, h i) * (∑ k ∈ S, ∑ i, (U i (lattice h k))^2) := by
  refine ⟨((576:ℝ)^Fintype.card ι)⁻¹,
    (4:ℝ)^Fintype.card ι * 400^Fintype.card ι, by positivity, by positivity, ?_⟩
  intro h Hmax R Ω m _ S g U
  let c := fun i k => U i (lattice h k)
  have a : 0 ≤ ∫ x, squaredField h Ω U x :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :=
    expansion_integrable m.pos coupled_factor S (c i)
  have e : (gridNorm h Ω U)^2 =
      ∑ i, ∫ x, expansion factor h S (c i) x * expansion factor h S (c i) x := by
    rw [gridNorm,Real.sq_sqrt a]
    simp only [squaredField,interior_expansion S g,sq]
    exact integral_finsetSum _ b
  rw [e,Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => expansion_lower m.pos S (c i)),
    Finset.sum_le_sum (fun i _ => expansion_upper m.pos S (c i))⟩

#print axioms grid_equivalence

end NonLocalLib.Application.S12.Interpolation
