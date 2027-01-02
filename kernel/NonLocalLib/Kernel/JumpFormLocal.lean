module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormBaire
public import NonLocalLib.Kernel.JumpFormConvex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# What a uniform slope bound implies for nearby mixtures
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

theorem estimate (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) (hu : u ∈ disk μ Ω k)
    {δ K t : ℝ} (hs : ∀ y ∈ disk μ Ω k, ‖y-u‖ < δ → Slope Ω k K y)
    (ht : 0 < t) (ht' : t < 1) (hd : t*(1+‖u‖) < δ)
    (hv : v ∈ disk μ Ω k) (hn : ‖v‖ ≤ 1) :
    2*(1-t)*t*form k u v + t^2*energy k v ≤ K*(t*‖v‖) := by
  obtain ⟨hz,he⟩ := mix_energy hm hk hu hv ht ht'
  have hd' : ‖mix u v t-u‖ < δ := by
    rw [show mix u v t-u = t • (v-u) by unfold mix; module,norm_smul,Real.norm_of_nonneg ht.le]
    apply lt_of_le_of_lt _ hd
    exact mul_le_mul_of_nonneg_left ((norm_sub_le v u).trans (add_le_add hn le_rfl)) ht.le
  obtain ⟨hy,hy'⟩ := dilate hu.1 (1-t)
  have h := hs _ hz hd' _ hy
  rw [he,hy',show mix u v t-(1-t) • u = t • v by unfold mix; abel,
    norm_smul,Real.norm_of_nonneg ht.le] at h
  linarith only [h]

end NonLocalLib.Kernel.JumpForm
