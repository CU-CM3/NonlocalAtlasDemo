module

public import NonLocalLib.Application.P2
public import NonLocalLib.Kernel.Trajectory
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P2Work

open MeasureTheory Function Set NonLocalLib.Application.P2
open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- Internal force work, with the sign and the unhalved directed force
state of (66). The neighborhood has already been extended by zero. -/
theorem internalPower {T : X → X → Vec3} {H : X → Set X} {ρ : X → ℝ} {v a b : X → Vec3}
    (hm : Motion μ H T ρ a b) (hs : ∀ x y, x ∈ H y ↔ y ∈ H x)
    (hz : ∀ x y, y ∉ H x → T x y = 0)
    (hi : Integrable (uncurry (directed T)) (μ.prod μ))
    (hl : Integrable (fun z : X × X => ⟪v z.1, T z.1 z.2⟫) (μ.prod μ))
    (hr : Integrable (fun z : X × X => ⟪v z.2, T z.1 z.2⟫) (μ.prod μ))
    (hk : Integrable (fun x => ⟪v x, ρ x • a x⟫) μ)
    (hb : Integrable (fun x => ⟪v x, b x⟫) μ) :
    (∫ x, ⟪v x, ρ x • a x⟫ ∂μ) -
      (∫ x, ⟪v x, b x⟫ ∂μ) =
      -(∫ z : X × X, ⟪v z.2 - v z.1, T z.1 z.2⟫ ∂μ.prod μ) := by
  rw [← integral_sub hk hb, ← integral_neg]
  calc
    _ = ∫ x, innerSL ℝ (v x) (net μ (directed T) x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hm.ambient hs hz] with x hx
      rw [hx, inner_add_right, add_sub_cancel_right]
      rfl
    _ = _ := by
      rw [tested_exchange (T := fun x => innerSL ℝ (v x)) hi hl hr]
      simp only [inner_sub_left, neg_sub]
      rfl

-- claim: P2-result-4@1
/-- Proposition 10.1, (63)–(68). Derive the work identity over [0,t]
from the local motion equation and the differential kinetic and elastic
energy formulas. The latter are hypotheses: regularity for differentiating
the two body integrals and the constitutive chain rule are not established
here. Both initial energies vanish; work starts at time zero. -/
theorem elastic {H : X → Set X} {ρ : X → ℝ} {T : ℝ → X → X → Vec3}
    {v a b : ℝ → X → Vec3} {K W : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hk₀ : K 0 = 0) (hw₀ : W 0 = 0)
    (hs : ∀ x y, x ∈ H y ↔ y ∈ H x)
    (hm : ∀ s ∈ Icc 0 t, Motion μ H (T s) ρ (a s) (b s))
    (hz : ∀ s ∈ Icc 0 t, ∀ x y, y ∉ H x → T s x y = 0)
    (hi : ∀ s ∈ Icc 0 t, Integrable (uncurry (directed (T s))) (μ.prod μ))
    (hl : ∀ s ∈ Icc 0 t, Integrable
      (fun z : X × X => ⟪v s z.1, T s z.1 z.2⟫) (μ.prod μ))
    (hr : ∀ s ∈ Icc 0 t, Integrable
      (fun z : X × X => ⟪v s z.2, T s z.1 z.2⟫) (μ.prod μ))
    (hk : ∀ s ∈ Icc 0 t, Integrable (fun x => ⟪v s x, ρ x • a s x⟫) μ)
    (hb : ∀ s ∈ Icc 0 t, Integrable (fun x => ⟪v s x, b s x⟫) μ)
    (hp : IntervalIntegrable (fun s => ∫ x, ⟪v s x, b s x⟫ ∂μ) volume 0 t)
    (hK : ∀ s ∈ Icc 0 t, HasDerivWithinAt K
      (∫ x, ⟪v s x, ρ x • a s x⟫ ∂μ) (Icc 0 t) s)
    (hW : ∀ s ∈ Icc 0 t, HasDerivWithinAt W
      (∫ z : X × X, ⟪v s z.2 - v s z.1, T s z.1 z.2⟫ ∂μ.prod μ) (Icc 0 t) s) :
    (∫ s in (0 : ℝ)..t, ∫ x, ⟪v s x, b s x⟫ ∂μ) = K t + W t := by
  have h (s : ℝ) (h₀ : s ∈ Icc 0 t) : HasDerivWithinAt (fun r => K r + W r)
      (∫ x, ⟪v s x, b s x⟫ ∂μ) (Icc 0 t) s := by
    have hwork := internalPower (hm s h₀) hs (hz s h₀) (hi s h₀) (hl s h₀) (hr s h₀)
      (hk s h₀) (hb s h₀)
    convert (hK s h₀).add (hW s h₀) using 1
    linarith only [hwork]
  have hc : ContinuousOn (fun r => K r + W r) (Icc 0 t) :=
    fun s h₀ => (h s h₀).continuousWithinAt
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc
    (fun s hs => (h s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)) hp
  simpa only [hk₀, hw₀, add_zero, sub_zero] using eq
#print axioms elastic

end NonLocalLib.Application.P2Work
