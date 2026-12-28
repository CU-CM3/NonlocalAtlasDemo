module

public import NonLocalLib.Kernel.SliceJumps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Identification of the density as the essential derivative almost everywhere -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

variable (R : Derivative D u)

open scoped Classical

theorem Derivative.gradient (hD : IsOpen D) (hu : IntegrableOn u D) :
    ∀ᵐ x ∂volume.restrict D, EssentialDerivAt u (R.g x) x := by
  let S := D \ (R.J : Set ℝ)
  have ht (x : S) : ∃ A B, Near R x.val A B := R.near hD x.prop.1
  choose l r h using ht
  let I (x : S) := Ioo (l x) (r x)
  obtain ⟨F,hF,hU⟩ := TopologicalSpace.isOpen_iUnion_countable I (fun _ => isOpen_Ioo)
  have hloc (x : S) : ∀ᵐ y ∂volume, y ∈ I x → EssentialDerivAt u (R.g y) y :=
    (ae_restrict_iff' measurableSet_Ioo).mp ((h x).slope hu x.prop.2)
  have hs : ∀ᵐ y ∂volume, ∀ x ∈ F, y ∈ I x → EssentialDerivAt u (R.g y) y :=
    (ae_ball_iff hF).mpr fun x _ => hloc x
  have hj : ∀ᵐ x ∂volume, x ∉ R.J := by
    rw [ae_iff]
    simpa using R.J.finite_toSet.measure_zero (volume : Measure ℝ)
  rw [ae_restrict_iff' hD.measurableSet]
  filter_upwards [hs,hj] with y hy h₀ h₁
  have hm : y ∈ ⋃ x ∈ F, I x := by
    rw [hU]
    exact Set.mem_iUnion.mpr ⟨⟨y,h₁,h₀⟩,(h ⟨y,h₁,h₀⟩).mem⟩
  obtain ⟨x,hx,hi⟩ := Set.mem_iUnion₂.mp hm
  exact hy _ hx hi

#print axioms Derivative.gradient
end NonLocalLib.Kernel.SliceLimit
