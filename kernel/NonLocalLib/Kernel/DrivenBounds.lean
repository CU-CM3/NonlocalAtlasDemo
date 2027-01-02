module

public import NonLocalLib.Kernel.DrivenGronwall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Separate bounds for the two uniform norms and the integrated energy

The dual and spatial norms can be evaluated at different times. Their
maxima need not occur at the same point. The time integral uses one
quarter of the bond integral, as in the Neumann energy convention.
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

def bill (a b : Run D) (T : ℝ) := accum (forcing a b) T

def dissipation (K : Ambient d → Ambient d → ℝ) (a b : Run D) (T : ℝ) :=
  ∫ t in (0:ℝ)..T, interaction K a b t / 2

theorem dissipation_eq (K : Ambient d → Ambient d → ℝ) (a b : Run D) (T : ℝ) :
    dissipation K a b T = accum (interaction K a b) T / 2 := by
  rw [dissipation,intervalIntegral.integral_div,accum]

theorem bill_nonneg (a b : Run D) (hT : 0 ≤ T) : 0 ≤ bill a b T :=
  accum_pos (fun _ => sq_nonneg _) hT

theorem bill_eq (a b : Run D) (hT : 0 ≤ T) :
    bill a b T = ∫ t, ‖a.g t - b.g t‖^2 ∂time T := by
  rw [bill,accum,intervalIntegral.integral_of_le hT,time,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rfl

def control (τ T L : ℝ) (a b : Run D) (r : Vector D) :=
  Real.exp (rate L τ * T) * (‖r‖^2 + τ * ‖a.u 0-b.u 0‖^2 + bill a b T)

theorem Driven.prefix_bound (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (hτ : 0 < τ) (hr : Represents (a.u 0-b.u 0) r)
    (hk : ∀ x y, 0 ≤ K x y) (hg : Nondecreasing γ) (hp : Perturbation P L)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    total a b r K τ t ≤ control τ T L a b r := by
  refine (ha.gronwall hb hT hτ hr hk hg hp ht).trans (mul_le_mul ?_ ?_ ?_ (Real.exp_pos _).le)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (rate_nonneg hp.1 hτ))
  · exact add_le_add_right (accum_mono (ha.forcing_int hb) (fun _ => sq_nonneg _)
      ht.1 ht.2 le_rfl) _
  exact add_nonneg (by positivity) (accum_pos (fun _ => sq_nonneg _) ht.1)

theorem Driven.stability (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (hτ : 0 < τ) (hr : Represents (a.u 0-b.u 0) r)
    (hk : ∀ x y, 0 ≤ K x y) (hg : Nondecreasing γ) (hp : Perturbation P L)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dual D (a.u s-b.u s)^2 + τ * ‖a.u t-b.u t‖^2 + dissipation K a b T ≤
      3 * control τ T L a b r := by
  have h := fun x (hx : x ∈ Icc (0:ℝ) T) => ha.prefix_bound hb hT hτ hr hk hg hp hx
  have h₁ : dual D (a.u s-b.u s)^2 ≤ control τ T L a b r := by
    refine (pow_le_pow_left₀ (dual_nonneg _ _)
      (ha.representation hb hT hr hs).dual_bound 2).trans (le_trans ?_ (h s hs))
    have hi : 0 ≤ accum (RegionField.interaction K a b) s :=
      accum_pos (fun _ => form_pos hk _) hs.1
    unfold total
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  have h₂ := (running_lower hk ht.1 τ a b r).trans (h t ht)
  have h₃ : dissipation K a b T ≤ control τ T L a b r := by
    apply le_trans _ (h T ⟨hT,le_rfl⟩)
    have hi : 0 ≤ accum (RegionField.interaction K a b) T :=
      accum_pos (fun _ => form_pos hk _) hT
    rw [dissipation_eq,total]
    linarith [sq_nonneg ‖fluxPath a b r T‖,mul_nonneg hτ.le (sq_nonneg ‖(a.u-b.u) T‖)]
  rw [Pi.sub_apply] at h₂
  linarith

end NonLocalLib.Kernel.RegionField
