module

public import NonLocalLib.Application.P5SignedCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · The diagonal mass in a zero layer

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Section 3.2, pp. 13–14. Under the actual horizon support condition,
testing by an interior field replaces the restricted row integral by the
ball integral. The factor two comes from both endpoints.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open BoundedAverage
variable {a : ℝ → ℝ} {M N : ℝ}

open Metric
variable {U : Set (V d)} {D : ℝ}

def selfDensity (a : ℝ → ℝ) (v u : H Ω) (p : V d × V d) :=
  a ‖p.2-p.1‖ * ⟪v p.1,u p.1⟫

def perturbation (a : ℝ → ℝ) (v u : H Ω) (p : V d × V d) :=
  a ‖p.2-p.1‖ * ⟪v p.1,u p.2 - u p.1⟫

def signedMass (d : ℕ) (a : ℝ → ℝ) (D : ℝ) :=
  2 * ∫ z in ball (0:V d) D, a ‖z‖

theorem self_integrable (hm : Measurable a)
    (hi : Integrable (profile (d:=d) a) volume) (v u : H Ω) :
    Integrable (selfDensity a v u) (both Ω) := by
  have h := (upper_estimate hm hi v).1.add (upper_estimate hm hi u).1
  apply h.mono'
  · exact ((hm.comp (measurable_snd.sub measurable_fst).norm).mul
      (((Lp.stronglyMeasurable v).measurable.inner
        (Lp.stronglyMeasurable u).measurable).comp measurable_fst)).aestronglyMeasurable
  filter_upwards with p
  simp only [selfDensity,Pi.add_apply,upper,Real.norm_eq_abs,abs_mul,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖v p.1‖ - ‖u p.1‖)]

theorem mass_row (hΩ : MeasurableSet Ω)
    (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω)
    (hs : ∀ r, D ≤ r → a r = 0) (x : V d) (hx : x ∈ U) :
    (∫ y in Ω, a ‖y-x‖) = ∫ z in ball (0:V d) D, a ‖z‖ := by
  have h₁ : Function.support (fun y : V d => a ‖y-x‖) ⊆ Ω := by
    intro y hy
    apply hd x hx
    exact lt_of_not_ge (fun h => hy (hs _ h))
  have h₂ : Function.support (fun z : V d => a ‖z‖) ⊆ ball (0:V d) D := by
    intro z hz
    rw [mem_ball,dist_zero_right]
    exact lt_of_not_ge (fun h => hz (hs _ h))
  have short {g : V d → ℝ} {S : Set (V d)} (h : Function.support g ⊆ S) :
      S.indicator g = g := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    rw [indicator_of_notMem hz]
    exact (not_ne_iff.mp fun he => hz (h he)).symm
  rw [← integral_indicator hΩ,short h₁,
    ← integral_indicator measurableSet_ball,short h₂]
  exact integral_sub_right_eq_self (fun z : V d => a ‖z‖) x

theorem Confined.signed_diagonal (hΩ : MeasurableSet Ω)
    (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω)
    (hm : Measurable a) (hi : Integrable (profile (d:=d) a) volume)
    (hs : ∀ r, D ≤ r → a r = 0) {v : H Ω} (hv : Confined U v) (u : H Ω) :
    2 * (∫ p, selfDensity a v u p ∂both Ω) = signedMass d a D * ⟪v,u⟫ := by
  rw [integral_prod _ (self_integrable hm hi v u),signedMass,mul_assoc,L2.inner_def,
    ← integral_const_mul (∫ z in ball (0:V d) D, a ‖z‖)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  change (∫ y in Ω, a ‖y-x‖ * ⟪v x,u x⟫) = _
  rw [integral_mul_const]
  by_cases h : x ∈ U
  · rw [mass_row hΩ hd hs x h]
  simp [hx h]

theorem Confined.split (hΩ : MeasurableSet Ω)
    (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω)
    (hm : Measurable a) (hi : Integrable (profile (d:=d) a) volume)
    (hs : ∀ r, D ≤ r → a r = 0) {v : H Ω} (hv : Confined U v) (u : H Ω) :
    2 * (∫ p, perturbation a v u p ∂both Ω) =
      2 * (∫ p, mixedDensity a v u p ∂both Ω) - signedMass d a D * ⟪v,u⟫ := by
  have he : perturbation a v u = mixedDensity a v u - selfDensity a v u := by
    funext p
    rw [perturbation,Pi.sub_apply,mixedDensity,selfDensity,inner_sub_right,mul_sub]
  rw [he,integral_sub' (mixed_control hm hi v u).1 (self_integrable hm hi v u),mul_sub,
    hv.signed_diagonal hΩ hd hm hi hs u]

#print axioms Confined.split

end NonLocalLib.Application.P5
