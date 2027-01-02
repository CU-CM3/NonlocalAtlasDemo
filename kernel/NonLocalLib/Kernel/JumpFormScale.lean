module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormBasic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Homogeneity on the constrained domain
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

def disk (μ : Measure X) (Ω : Set X) (k : X × X → ℝ) :=
  {u ∈ domain μ Ω k | energy k u ≤ 1}

theorem dilate (hu : u ∈ domain μ Ω k) (s : ℝ) :
    s • u ∈ domain μ Ω k ∧ energy k (s • u) = s^2*energy k u := by
  have h : integrand k (s • u : Space μ) =ᵐ[μ.prod μ] fun z => s^2*integrand k u z := by
    filter_upwards [change k (Lp.coeFn_smul s u)] with z he
    rw [he]
    simp only [integrand,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨⟨?_,(hu.2.const_mul (s^2)).congr h.symm⟩,?_⟩
  · filter_upwards [hu.1,Lp.coeFn_smul s u] with x hx he h₀
    simp [he,hx h₀]
  · rw [energy,energy,integral_congr_ae h,integral_const_mul]

theorem opposite (hu : u ∈ disk μ Ω k) :
    -u ∈ disk μ Ω k ∧ energy k (-u) = energy k u := by
  obtain ⟨hd,he⟩ := dilate hu.1 (-1)
  norm_num at hd he
  exact ⟨⟨hd,he.le.trans hu.2⟩,he⟩

end NonLocalLib.Kernel.JumpForm
