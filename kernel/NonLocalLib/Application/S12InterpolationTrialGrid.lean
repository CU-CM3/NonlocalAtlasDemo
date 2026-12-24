module

public import NonLocalLib.Application.S12InterpolationTrialRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Interior coefficients and finite lattice support

Only sampled values matter. Arbitrary ambient functions
with zero coefficients at all exterior grid sites have
bounded representatives for their grid values. The RK
trial field and its actual operator rows are unchanged.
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

def InteriorArray (h : ι → ℝ) (Ω : Set (ι → ℝ)) (U : Displacement ι) : Prop :=
  ∀ j k, lattice h k ∉ Ω → U j (lattice h k) = 0

def gridBox (h : ι → ℝ) (R : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc ⌈-R/h j⌉ ⌊R/h j⌋

theorem in_gridBox (m : Mesh h Hmax) {k : ι → ℤ}
    (e : ‖lattice h k‖ ≤ R) : k ∈ gridBox h R := by
  apply Fintype.mem_piFinset.mpr
  intro j
  obtain ⟨l,r⟩ := abs_le.mp ((coordinate_bound (lattice h k) j).trans e)
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ((div_le_iff₀ (m.pos j)).mpr l),
    Int.le_floor.mpr ((le_div_iff₀ (m.pos j)).mpr r)⟩

omit [DecidableEq ι] in
theorem RK_same (h : ι → ℝ) (e : ∀ k, u (lattice h k) = v (lattice h k)) :
    RK h u = RK h v := by
  funext x
  exact tsum_congr fun k => by rw [e k]

omit [DecidableEq ι] in
theorem interior_reconstruction (z : InteriorArray h Ω U) (i : ι) :
    reconstruct h Ω (U i) = RK h (U i) := by
  apply RK_same
  intro k
  by_cases e : lattice h k ∈ Ω
  · exact indicator_of_mem e _
  rw [indicator_of_notMem e,z i k e]

theorem interior_coefficients (m : Mesh h Hmax) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (z : InteriorArray h Ω U) : ∃ A, 0 ≤ A ∧ ∀ j k, |U j (lattice h k)| ≤ A := by
  let P (j : ι) := ∑ k ∈ gridBox h R, |U j (lattice h k)|
  have p (j : ι) : 0 ≤ P j := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ j, P j,Finset.sum_nonneg (fun j _ => p j),?_⟩
  intro i k
  refine le_trans ?_ (Finset.single_le_sum (f := P) (fun j _ => p j) (Finset.mem_univ i))
  by_cases e : lattice h k ∈ Ω
  · exact Finset.single_le_sum (f := fun k => |U i (lattice h k)|)
      (fun _ _ => abs_nonneg _) (in_gridBox m (bounded _ e))
  rw [z i k e,abs_zero]
  exact p i

theorem array_rows (m : Mesh h Hmax) (q : Moment ν)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (z : InteriorArray h Ω U) : Rows ν h U := by
  let A (j : ι) := (Set.range (lattice h)).indicator (U j)
  have e (j : ι) : RK h (A j) = RK h (U j) :=
    RK_same h (fun k => indicator_of_mem (Set.mem_range_self k) _)
  obtain ⟨B,hb,p⟩ := interior_coefficients m bounded z
  have a : Coefficients A := by
    refine ⟨B,hb,?_⟩
    intro j y
    by_cases hy : y ∈ Set.range (lattice h)
    · obtain ⟨k,rfl⟩ := hy
      simpa [A,Set.mem_range_self] using p j k
    simpa [A,hy] using hb
  have c := trial_rows m q a
  have k : project h A = project h U := funext e
  exact ⟨fun i j x => by rw [← e];exact c.pair i j x,
    fun j x => by rw [← e];exact c.inner j x,
    fun i x => by rw [← k];exact c.outer i x⟩

#print axioms array_rows

end NonLocalLib.Application.S12.Interpolation
