module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Short normalized vectors from unbounded Rayleigh quotients
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

def Unbounded (μ : Measure X) (Ω : Set X) (k : X × X → ℝ) :=
  ∀ ρ : ℝ, 0 < ρ → ∃ u ∈ domain μ Ω k, ‖u‖^2 < ρ * energy k u

theorem norm_one (h : Unbounded μ Ω k) {ε : ℝ} (he : 0 < ε) :
    ∃ v ∈ disk μ Ω k, energy k v = 1 ∧ ‖v‖ < ε := by
  obtain ⟨u,hu,hv⟩ := h _ (sq_pos_of_pos he)
  have hq : 0 < energy k u := pos_of_mul_pos_right ((sq_nonneg _).trans_lt hv) (sq_nonneg _)
  let a := (Real.sqrt (energy k u))⁻¹
  have hp : a^2 = (energy k u)⁻¹ := by unfold a; rw [inv_pow,Real.sq_sqrt hq.le]
  obtain ⟨hz,hz'⟩ := dilate hu a
  rw [hp,inv_mul_cancel₀ hq.ne'] at hz'
  refine ⟨a • u,⟨hz,hz'.le⟩,hz',?_⟩
  rw [norm_smul,Real.norm_of_nonneg (by unfold a; positivity : 0 ≤ a)]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [mul_pow,hp,inv_mul_eq_div,div_lt_iff₀ hq]
  exact hv

end NonLocalLib.Kernel.JumpForm
