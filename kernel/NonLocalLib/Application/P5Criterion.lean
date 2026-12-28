module

public import NonLocalLib.Application.P5Mass
public import NonLocalLib.Kernel.Coercivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# P5 · Leading inverse and the signed mass criterion

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Theorem 3.4. Start with the diagonal identity for the actual projected
form and the weak perturbation equation. Deduce invertibility by coercivity
and prove the compactness criterion without assuming compactness of either
integral term.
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

variable {W : Submodule ℝ (H Ω)} {U : Set (V d)} {D : ℝ}

theorem leading_inverse [CompleteSpace W]
    (hΩ : IsOpen Ω) (hU : MeasurableSet U) (hc : IsCompact (closure U))
    (hi : closure U ⊆ Ω) (hv : ∀ v : W, Confined U (v : H Ω))
    (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) (hs : PositiveMass d ρ)
    (L : W →L[ℝ] W) (hE : ∀ v : W, ⟪L v,v⟫ = -energy ρ (v : H Ω)) :
    ∃ T : W ≃L[ℝ] W, ∀ v, T v = L v := by
  obtain ⟨C,hC,hb⟩ := energy_control hΩ hU hc hi hp (hL.continuous_mul (continuous_norm.pow 2)) hs
  have hh (v : W) : C⁻¹ * ‖v‖ ^ 2 ≤ ⟪(-L) v,v⟫ := by
    change _ ≤ ⟪-(L v),v⟫
    rw [inner_neg_left,hE,neg_neg,inv_mul_le_iff₀ hC]
    exact hb _ (hv v) (integrable_bound Ω hme hp (profile_integrable hL hK) v.val).1
  obtain ⟨S,h₁,h₂,_⟩ := Coercivity.inverse (inv_pos.mpr hC) hh
  have hleft : Function.LeftInverse (⇑(-S)) (⇑L) := by
    intro v
    change -(S (L v)) = v
    rw [← map_neg]
    exact h₁ v
  have hright : Function.RightInverse (⇑(-S)) (⇑L) := by
    intro v
    change L (-(S v)) = v
    rw [map_neg]
    exact h₂ v
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap L (-S)
    (ContinuousLinearMap.ext hright) (ContinuousLinearMap.ext hleft),fun _ => rfl⟩

theorem mass_criterion [CompleteSpace W]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hU : MeasurableSet U) (hc : IsCompact (closure U))
    (hi : closure U ⊆ Ω) (hv : ∀ v : W, Confined U (v : H Ω))
    (hdim : ¬FiniteDimensional ℝ W)
    (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) (hs : PositiveMass d ρ)
    (ham : Measurable a) (hai : Integrable (profile (d:=d) a) volume)
    (ha : ∀ r, D ≤ r → a r = 0)
    (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω)
    (L : W →L[ℝ] W) (hE : ∀ v : W, ⟪L v,v⟫ = -energy ρ (v : H Ω))
    (K : H Ω →L[ℝ] W)
    (hF : ∀ u (v : W), ⟪v,L (K u)⟫ = 2 * ∫ p, perturbation a (v : H Ω) u p ∂both Ω) :
    IsCompactOperator K ↔ (∫ z in Metric.ball (0:V d) D, a ‖z‖) = 0 := by
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨T,hT⟩ := leading_inverse hΩ hU hc hi hv hme hp hL hK hs L hE
  let m := signedMass d a D
  let R := W.orthogonalProjectionOnto
  let C : H Ω →L[ℝ] W := (L.comp K) + m • R
  have hC : IsCompactOperator C := by
    apply signed_compact ham hai
    intro u v
    change ⟪v,L (K u) + m • W.orthogonalProjectionOnto u⟫ = _
    rw [inner_add_right]
    have he : ⟪v,m • W.orthogonalProjectionOnto u⟫ = signedMass d a D * ⟪(v : H Ω),u⟫ :=
      (real_inner_smul_right v (W.orthogonalProjectionOnto u) m).trans
        (congrArg (m * ·) (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v u))
    rw [he,hF,(hv v).split hΩ.measurableSet hd ham hai ha,sub_add_cancel]
  have hc' : IsCompactOperator K ↔ m = 0 := by
    refine P5Compact.zeroMass T C K R W.subtypeL m hdim hC
      (fun v => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v) ?_
    intro u
    rw [hT]
    exact (add_sub_cancel_right (L (K u)) (m • R u)).symm
  simpa only [m,signedMass,mul_eq_zero,OfNat.ofNat_ne_zero,false_or] using hc'

#print axioms mass_criterion

end NonLocalLib.Application.P5
