module

public import NonLocalLib.Application.S12InterpolationNormTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Interior displacement arrays and the extension to all sites

No ordering of the sites is required. The extension places
the given coefficients on the interior grid and zeros on
every other point. The readout is only at the grid sites,
not at arbitrary points of the physical domain.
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

variable {S : Finset (ι → ℤ)} {δ₀ : ℝ}

abbrev Values (ι : Type*) (S : Finset (ι → ℤ)) := S → ι → ℝ

def readout (h : ι → ℝ) (S : Finset (ι → ℤ)) (U : Displacement ι) : Values ι S :=
  fun k i => U i (lattice h k)

def extendValues (h : ι → ℝ) (a : Values ι S) : Displacement ι :=
  fun i x => ∑ k : S, if x = lattice h k then a k i else 0

omit [DecidableEq ι] [Fintype ι] in
theorem inject_lattice (m : Mesh h Hmax) : Injective (lattice h) := by
  intro p k e
  funext i
  have z : (p i:ℝ)*h i = (k i:ℝ)*h i := congrFun e i
  exact_mod_cast mul_right_cancel₀ (m.pos i).ne' z

omit [DecidableEq ι] in
theorem readout_extend (m : Mesh h Hmax) (a : Values ι S) :
    readout h S (extendValues h a) = a := by
  funext p i
  unfold readout extendValues
  rw [Finset.sum_eq_single p]
  · simp
  · intro k _ ne
    have e : lattice h p ≠ lattice h k :=
      fun q => ne (Subtype.ext (inject_lattice m q)).symm
    simp [e]
  simp

omit [DecidableEq ι] in
theorem extend_interior (g : SiteSet h Ω S) (a : Values ι S) :
    InteriorArray h Ω (extendValues h a) := by
  intro i k hk
  apply Finset.sum_eq_zero
  intro p _
  have e : lattice h k ≠ lattice h p := fun q => hk (q.symm ▸ (g p).mp p.property)
  simp [e]

omit [DecidableEq ι] in
theorem extend_sub (h : ι → ℝ) (a b : Values ι S) :
    extendValues h (a-b) = extendValues h a - extendValues h b := by
  funext i x
  simp only [extendValues,Pi.sub_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

omit [DecidableEq ι] in
theorem extend_smul (h : ι → ℝ) (a : Values ι S) (r : ℝ) :
    extendValues h (r • a) = r • extendValues h a := by
  funext i x
  simp only [extendValues,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

omit [DecidableEq ι] [Fintype ι] in
theorem readout_eq (g : SiteSet h Ω S) : readout h S U = readout h S V ↔
    ∀ i k, lattice h k ∈ Ω → U i (lattice h k) = V i (lattice h k) := by
  constructor
  · intro e i k hk
    exact congrFun (congrFun e ⟨k,(g k).mpr hk⟩) i
  intro e
  funext k i
  exact e i k ((g k).mp k.property)

#print axioms readout_extend

end NonLocalLib.Application.S12.Interpolation
