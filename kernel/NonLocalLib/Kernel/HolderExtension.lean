module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real-valued Hölder extension from a subset

The infimum construction preserves the Hölder constant. The supremum bound
is retained on the closure, where an extension is needed for boundary values.
-/

@[expose] public section
noncomputable section

open Metric Set Filter Topology

namespace NonLocalLib.Kernel.HolderExtension

variable {X : Type*} [MetricSpace X] {Ω : Set X} {v : X → ℝ} {C B α : ℝ}

def envelope (Ω : Set X) (v : X → ℝ) (C α : ℝ) (x : X) : ℝ :=
  sInf ((fun y => v y + C * (dist x y) ^ α) '' Ω)

/-- The infimum is attained in value on the initial set. -/
theorem extend (hne : Ω.Nonempty) (hα : α ∈ Ioc 0 1) (hC : 0 ≤ C)
    (hb : ∀ x ∈ Ω, |v x| ≤ B)
    (hv : ∀ x ∈ Ω, ∀ y ∈ Ω, |v x - v y| ≤ C * dist x y ^ α) :
    let F := envelope Ω v C α
    EqOn F v Ω ∧ Continuous F ∧
      (∀ x ∈ closure Ω, |F x| ≤ B) ∧ ∀ x y, |F x - F y| ≤ C * dist x y ^ α := by
  intro F
  have hle (x : X) (y : X) (hy : y ∈ Ω) : F x ≤ v y + C * dist x y ^ α := by
    apply csInf_le _ (mem_image_of_mem (fun t => v t + C * dist x t ^ α) hy)
    refine ⟨-B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (hb z hz)).1.trans
      (le_add_of_nonneg_right (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)))
  have hge {a : ℝ} {x : X} (h : ∀ y ∈ Ω, a ≤ v y + C * dist x y ^ α) : a ≤ F x := by
    apply le_csInf (hne.image _)
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have he : EqOn F v Ω := by
    intro x hx
    apply le_antisymm
    · simpa [Real.zero_rpow hα.1.ne'] using hle x x hx
    · exact hge (fun y hy => sub_le_iff_le_add'.mp
        ((le_abs_self _).trans (hv x hx y hy)))
  have hd (x y : X) : F x - F y ≤ C * dist x y ^ α := by
    apply sub_le_comm.mp
    apply hge
    intro z hz
    have ht := (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) hα.1.le).trans
      (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hα.1.le hα.2)
    have h' := mul_le_mul_of_nonneg_left ht hC
    linarith [hle x z hz]
  have hholder (x y : X) : |F x - F y| ≤ C * dist x y ^ α := by
    rw [abs_sub_le_iff]
    exact ⟨hd x y, by rw [dist_comm]; exact hd y x⟩
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim : Tendsto (fun y => C * dist y x ^ α) (𝓝 x) (𝓝 0) := by
      have hcont : Continuous (fun y => C * dist y x ^ α) :=
        continuous_const.mul ((Real.continuous_rpow_const hα.1.le).comp
          (continuous_id.dist continuous_const))
      simpa [Real.zero_rpow hα.1.ne'] using (hcont.continuousAt (x := x)).tendsto
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun y => by rw [Real.dist_eq]; exact hholder y x) hlim
  refine ⟨he, hc, ?_, hholder⟩
  have hsub : Ω ⊆ {x | |F x| ≤ B} := by
    intro x hx
    change |F x| ≤ B
    rw [he hx]
    exact hb x hx
  exact fun _ hx => closure_minimal hsub (isClosed_le hc.abs continuous_const) hx

end NonLocalLib.Kernel.HolderExtension
