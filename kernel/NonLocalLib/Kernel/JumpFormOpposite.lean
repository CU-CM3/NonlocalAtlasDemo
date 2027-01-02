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
# Canceling mixed terms with opposite variations
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

theorem flip (k : X × X → ℝ) (u v : Space μ) : form k u (-v) = -form k u v := by
  rw [form,form,← integral_neg]
  apply integral_congr_ae
  have h : ((-v : Space μ) : X → ℝ) =ᵐ[μ] (fun x => -v x) := Lp.coeFn_neg v
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae h]
    with z h₁ h₂
  rw [product,product,h₁,h₂]
  ring

theorem parameter (u : Space μ) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t*(1+‖u‖) < δ := by
  let t := min (1/2:ℝ) (δ/(2*(1+‖u‖)))
  have h : t ≤ δ/(2*(1+‖u‖)) := min_le_right _ _
  refine ⟨t,by unfold t; positivity,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  rw [le_div_iff₀ (by positivity)] at h
  linarith

end NonLocalLib.Kernel.JumpForm
