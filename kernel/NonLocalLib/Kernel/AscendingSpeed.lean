module

public import NonLocalLib.Kernel.BochnerPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.AscendingComparison
public import NonLocalLib.Kernel.AscendingSelection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A necessary speed bound along a sequence reaching the initial datum
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Ascending

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → H} {T a b h : ℝ}

theorem speed {S : Set ℝ} (ht : 0 < T) (hu : Path T u v)
    (hs : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → t ∈ S) (ho : Ordered S u v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ τ : ℕ → ℝ, Tendsto (fun i => u (τ i)) atTop (𝓝 (u 0)) ∧
      ∀ i, τ i ∈ S ∧ ‖v (τ i)‖ ≤ M := by
  have good : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → t ∈ S ∧ HasDerivAt u (v t) t := by
    filter_upwards [hs,hu.derivative] with t ht hd h
    exact ⟨ht h,hd h⟩
  obtain ⟨b,hb,_,hd⟩ := select good ht le_rfl
  have hb₀ := hb.1
  have hi (i : ℕ) : ∃ a ∈ Ioo 0 (min b (1/((i:ℝ)+1))), a ∈ S ∧ HasDerivAt u (v a) a :=
    select good (lt_min hb₀ (by positivity)) ((min_le_left _ _).trans hb.2.le)
  choose τ hτ hτ' using hi
  have h0 (i) : τ i ∈ Ioo 0 T :=
    ⟨(hτ i).1,((lt_min_iff.mp (hτ i).2).1.trans hb.2)⟩
  have he : Tendsto τ atTop (𝓝 0) :=
    squeeze_zero (fun i => (hτ i).1.le) (fun i => (lt_min_iff.mp (hτ i).2).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨‖v b‖,norm_nonneg _,τ,hu.approach ht h0 he,fun i => ⟨(hτ' i).1,
    hu.nondecreasing hs ho (hτ i).1 (lt_min_iff.mp (hτ i).2).1.le hb.2 (hτ' i).2 hd⟩⟩

#print axioms speed

end NonLocalLib.Kernel.Ascending
