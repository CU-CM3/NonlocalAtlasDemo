module

public import NonLocalLib.Kernel.DrivenPrimitives
public import NonLocalLib.Kernel.ACGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A stability estimate with a spatial L² load

The cumulative bond part has positive sign. The coefficient in
Gronwall depends on the viscosity and the Lipschitz constant, with
no dependence on the particular forcing or solution.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

open ViscousPhase DissipativePrimitive Trajectory

variable {D : Region d} {K : Ambient d → Ambient d → ℝ} {γ : ℝ → ℝ → Prop}
    {P : Field D → Field D} {τ T L : ℝ} {a b : Run D} {r : Vector D}

def rate (L τ : ℝ) := (1+2*L)/τ

theorem rate_nonneg (hL : 0 ≤ L) (ht : 0 < τ) : 0 ≤ rate L τ := by
  unfold rate
  positivity

theorem running_lower (hk : ∀ x y, 0 ≤ K x y) {t : ℝ} (ht : 0 ≤ t) (τ : ℝ)
    (a b : Run D) (r : Vector D) :
    τ * ‖(a.u-b.u) t‖^2 ≤ total a b r K τ t := by
  have he : 0 ≤ accum (interaction K a b) t := accum_pos (fun _ => form_pos hk _) ht
  unfold total
  linarith [sq_nonneg ‖fluxPath a b r t‖]

theorem Driven.growth (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (hτ : 0 < τ) (hr : Represents (a.u 0-b.u 0) r)
    (hk : ∀ x y, 0 ≤ K x y) (hg : Nondecreasing γ) (hp : Perturbation P L) :
    ∀ᵐ t ∂time T, deriv (total a b r K τ) t ≤
      rate L τ * total a b r K τ t + forcing a b t := by
  filter_upwards [(ha.total_derivative hb hT r).2,ha.tested_gap hb hT hr hg hp,
    show ∀ᵐ t ∂time T, t ∈ Icc 0 T from ae_restrict_mem measurableSet_Icc] with t hd h ht
  rw [hd,forcing]
  have hm := mul_le_mul_of_nonneg_left (running_lower hk ht.1 τ a b r) (rate_nonneg hp.1 hτ)
  rw [← mul_assoc,rate,div_mul_cancel₀ _ hτ.ne'] at hm
  unfold rate
  linarith only [hm,h,sq_nonneg (‖(a.g-b.g) t‖ - ‖(a.u-b.u) t‖)]

theorem Driven.gronwall (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (hτ : 0 < τ) (hr : Represents (a.u 0-b.u 0) r)
    (hk : ∀ x y, 0 ≤ K x y) (hg : Nondecreasing γ) (hp : Perturbation P L)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    total a b r K τ t ≤ Real.exp (rate L τ * t) *
      (‖r‖^2 + τ * ‖a.u 0-b.u 0‖^2 + accum (forcing a b) t) := by
  have hs : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT])
  have hz : total a b r K τ 0 = ‖r‖^2 + τ * ‖a.u 0-b.u 0‖^2 := by
    simp [total,fluxPath]
  rw [← hz]
  obtain ⟨hf,hd⟩ := primitive hT (ha.forcing_int hb)
  have hB : AbsolutelyContinuousOnInterval (fun s => rate L τ * s) 0 t :=
    (contDiff_const.mul contDiff_id).contDiffOn.absolutelyContinuousOnInterval
  apply ACGrowth.budget ht.1 ((ha.total_derivative hb hT r).1.mono hs)
    hB (mul_zero _) (hf.mono hs) (initial _)
  have hi : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset hi hd,ae_restrict_of_ae_restrict_of_subset hi
      (ha.growth hb hT hτ hr hk hg hp)] with s h h₁ h₂
  rw [h₁.deriv,show deriv (fun s => rate L τ * s) s = rate L τ by simp]
  exact ⟨accum_mono (ha.forcing_int hb) (fun _ => sq_nonneg _) h.1.le h.2 ht.2,
    rate_nonneg hp.1 hτ,h₂⟩

end NonLocalLib.Kernel.RegionField
