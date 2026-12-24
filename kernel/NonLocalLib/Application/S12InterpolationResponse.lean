module

public import NonLocalLib.Application.S12InterpolationSamples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · The projected bond energy is one correlation loss

A single directional contraction removes both tensor
indices. Reflection of the translation leaves the
aggregate correlation unchanged, so the two centered
increments have exactly the same coefficient pairing.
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

def rowWork (U : Displacement ι) (h : ι → ℝ) (x s : ι → ℝ) :=
  ∑ i, U i x * (-(∑ j, pairRow i j (RK h (U j)) x s))

def bondWork (U : Displacement ι) (h : ι → ℝ) (S : Finset (ι → ℤ)) (s : ι → ℝ) :=
  ∑ k : S, rowWork U h (lattice h k) s

omit [DecidableEq ι] in
theorem contracted_row (U : Displacement ι) (h : ι → ℝ) (x s : ι → ℝ) (i : ι) :
    (∑ j, pairRow i j (RK h (U j)) x s) =
      s i*((direction (project h U) s (x+s)+direction (project h U) s (x-s)-
        2*direction (project h U) s x)/2)/lengthSq s := by
  unfold direction project
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.sum_div,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold pairRow
  ring

omit [DecidableEq ι] in
theorem contracted_work (U : Displacement ι) (h : ι → ℝ) (x s : ι → ℝ) :
    rowWork U h x s = direction U s x *
      (direction (project h U) s x -
        (direction (project h U) s (x+s)+direction (project h U) s (x-s))/2)/lengthSq s := by
  unfold rowWork
  rw [show direction U s x = ∑ i, s i*U i x from rfl,
    Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [contracted_row]
  ring

omit [DecidableEq ι] in
theorem bond_loss (a : SiteSet h Ω S) (z : InteriorArray h Ω U) (s : ι → ℝ) :
    bondWork U h S s =
      loss h (fun k : S => k.val) (samples h S U s) s / lengthSq s := by
  let C := correlation h (fun k : S => k.val) (samples h S U s)
  have eq : bondWork U h S s = (C 0 - (C s + C (-s))/2)/lengthSq s := by
    unfold C bondWork
    rw [sample_correlation a z,sample_correlation a z,sample_correlation a z,
      ← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [contracted_work,add_zero,← sub_eq_add_neg]
    unfold samples
    ring
  unfold C at eq
  rw [eq,correlation_neg,loss]
  ring

theorem directional_floor (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (a : SiteSet h Ω S) (z : InteriorArray h Ω U) (s : ι → ℝ) (hs : ‖s‖ ≤ δ₀) :
    (1/3:ℝ)^Fintype.card ι * (∑ k : S, (samples h S U s k)^2) ≤
      chainConstant ι R H₀ δ₀ * bondWork U h S s := by
  rw [bond_loss a z]
  by_cases e : lengthSq s = 0
  · have k := length_dom s
    rw [e] at k
    have sz : s = 0 := norm_eq_zero.mp (by nlinarith)
    simp [sz,samples,direction,lengthSq]
  have p := lt_of_le_of_ne (length_nonneg s) (Ne.symm e)
  rw [← mul_div_assoc,le_div_iff₀ p]
  exact chain_floor m le hp hr (fun j : S => j.val) Subtype.val_injective
    (fun j => bounded _ ((a _).mp j.property)) _ _ hs

#print axioms directional_floor

end NonLocalLib.Application.S12.Interpolation
