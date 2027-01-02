module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormBasic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Parallelogram accounting for an energy competitor
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

def middle (u v : Space μ) := (1/2:ℝ) • (u+v)

theorem middle_ae (u v : Space μ) : (middle u v : X → ℝ) =ᵐ[μ] fun x => (u x+v x)/2 := by
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (u+v),Lp.coeFn_add u v] with x he hx
  rw [middle,he,Pi.smul_apply,hx,Pi.add_apply,smul_eq_mul]
  ring

theorem middle_dist (u v : Space μ) : ‖u-middle u v‖ = ‖u-v‖/2 := by
  have he : u-middle u v = (1/2:ℝ) • (u-v) := by unfold middle; module
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem middle_energy (hu : u ∈ domain μ Ω k) (hv : v ∈ domain μ Ω k)
    (hd : u-v ∈ domain μ Ω k) :
    middle u v ∈ domain μ Ω k ∧ energy k (middle u v) =
      (energy k u+energy k v)/2 - energy k (u-v)/4 := by
  let F := fun z => (integrand k u z+integrand k v z)/2-integrand k (u-v : Space μ) z/4
  have he : integrand k (middle u v) =ᵐ[μ.prod μ] F := by
    filter_upwards [change k (middle_ae u v),change k (Lp.coeFn_sub u v)] with z h₁ h₂
    unfold F
    rw [h₁,h₂]
    simp only [integrand,Pi.sub_apply]
    ring
  have hi := (hu.2.add hv.2).div_const (2:ℝ)
  simp only [Pi.add_apply] at hi
  have hj := hd.2.div_const (4:ℝ)
  have hI : Integrable F (μ.prod μ) := hi.sub hj
  refine ⟨⟨?_,hI.congr he.symm⟩,?_⟩
  · filter_upwards [hu.1,hv.1,middle_ae u v] with x hx hy hxy h
    simp [hxy,hx h,hy h]
  · unfold energy
    rw [integral_congr_ae he]
    unfold F
    rw [integral_sub hi hj,integral_div,integral_div,integral_add hu.2 hv.2]

end NonLocalLib.Kernel.JumpForm
