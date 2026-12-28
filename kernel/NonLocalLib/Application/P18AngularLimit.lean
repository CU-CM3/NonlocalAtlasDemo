module

public import NonLocalLib.Kernel.SliceAngularField
public import NonLocalLib.Application.P18P19Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Lipton 2014, Theorem 4.4, (4.46)–(4.49) and (2.8) -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18Angular
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit


open scoped ENNReal RealInnerProductSpace

variable {U : Set (Body 2)} {q : Body 2} {J : ℝ → ℝ} {K : ℝ}

abbrev bonds (U : Set (Body 2)) (J : ℝ → ℝ) :=
  (volume.restrict U).prod (bondMeasure 2 1 J)

theorem planar_moment (hj : Measurable J) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) (hq : ‖q‖ = 1)
    (G H : Body 2 → Body 2) (v w : Lp ℝ 2 (bonds U J))
    (hv : ∀ᵐ p ∂bonds U J, v p = ⟪G p.1,direction q p.2⟫)
    (hw : ∀ᵐ p ∂bonds U J, w p = ⟪H p.1,direction q p.2⟫) :
    ⟪v,w⟫ = Real.pi * radialMass 2 J * ∫ x in U, ⟪G x,H x⟫ := by
  have he : volume.real (Metric.ball (0:Body 2) 1) = Real.pi := by
    rw [measureReal_def,EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  rw [bond_field_product (σ := volume.restrict U) hj hK hJ hq G H v w hv hw,he]

-- claim: P18-t4-4@1
/-- With the stable strain and test limits identified as projections,
prove (4.49) with the bond measure and the factor π in (2.8). This
removes the angular identity input from the scalar pairing limit.
The convergence of the stable strains and estimates on the discarded
sets still have to be established for the physical sequence. -/
theorem physical_pair (hj : Measurable J) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) (hq : ‖q‖ = 1)
    [IsFiniteMeasure (volume.restrict U)]
    {F V W : ℕ → Lp ℝ 2 (bonds U J)} {v w : Lp ℝ 2 (bonds U J)}
    {s : ℕ → Body 2 × Body 2 → ℝ} {D : ℕ → Set (Body 2 × Body 2)}
    {B C M : ℝ} {p : ℝ → ℝ} (G H : Body 2 → Body 2)
    (hv : ∀ᵐ x ∂bonds U J, v x = ⟪G x.1,direction q x.2⟫)
    (hw : ∀ᵐ x ∂bonds U J, w x = ⟪H x.1,direction q x.2⟫)
    (hc : ContinuousWithinAt p (Ici 0) 0) (ha : ∀ r ≥ 0, |p r| ≤ M)
    (hb : 0 ≤ B) (hd : ∀ n, MeasurableSet (D n))
    (tiny : Tendsto (fun n => (bonds U J).real (D n)) atTop (𝓝 0))
    (norms : ∀ n, ‖V n‖^2 + ‖F n‖^2 ≤ C)
    (scale : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᵐ x ∂bonds U J, s n x ∈ Icc 0 δ)
    (test : ∀ n, ∀ᵐ x ∂bonds U J, |W n x| ≤ B)
    (law : ∀ n, ∀ᵐ x ∂bonds U J, (x ∈ D n → V n x = 0) ∧
      (x ∉ D n → F n x = 2*V n x*p (s n x*(V n x)^2)))
    (weak : ∀ r, Tendsto (fun n => ⟪V n,r⟫) atTop (𝓝 ⟪v,r⟫))
    (strong : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => ⟪F n,W n⟫) atTop
      (𝓝 (2*(Real.pi*p 0*radialMass 2 J) * ∫ x in U, ⟪G x,H x⟫)) := by
  have := weight_finite 2 (by norm_num : (0:ℝ) ≤ 1) hK (fun r hr => (hJ r hr).2)
  apply P18P19.Derivative.scalarPair hc ha hb hd tiny norms scale test law weak strong
  rw [planar_moment hj hK hJ hq G H v w hv hw]
  ring

#print axioms planar_moment
#print axioms physical_pair
end NonLocalLib.Application.P18Angular
