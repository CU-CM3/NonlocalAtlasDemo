module
public import NonLocalLib.Application.P18ReactionLimit
public import NonLocalLib.Kernel.PairedLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The weak wave balance with a time-dependent spatial test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
variable {load : ℝ → SliceField U ℝ}
  {u₀ v₀ : SliceField U ℝ} {D : ℕ → Set (Body 2)}
  {X V A R : ℕ → ℝ → SliceField U ℝ}
variable {Y Ψ dΨ d₂Ψ : ℝ → SliceField U ℝ} {Φ : ℝ → Body 2 → ℝ}
  {Γ : ℝ → Body 2 → Body 2}

-- claim: P18-t3-4@1
/-- Test the equation against moving interior probes. The microscopic
energy and the force domination are derived within the theorem. -/
theorem wave_by_curves (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hm : ∀ n, Motion ρ T load (physicalEnergy U (D n) J f (δ n))
      (X n) (V n) (A n) (R n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (hT : 0 ≤ T) (ht : Tendsto δ atTop (𝓝 0))
    (ha : ∀ n, ContinuousOn (A n) (Icc 0 T))
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (Y t)))
    (hg : ∀ t ∈ Icc 0 T, radialMass 2 J ≠ 0 → MemLp (Γ t) 2 (volume.restrict U))
    (hmean : ∀ t ∈ Icc 0 T, meanGradient U (Y t) (Γ t))
    (hφ : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (Φ t))
    (hk : ∀ t ∈ Icc 0 T, HasCompactSupport (Φ t))
    (hs : ∀ t ∈ Icc 0 T, tsupport (Φ t) ⊆ U)
    (hM : ∀ t ∈ Icc 0 T, ∀ x, ‖gradient (Φ t) x‖ ≤ M)
    (hΨ : ∀ t ∈ Icc 0 T, ⇑(Ψ t) =ᵐ[volume.restrict U] Φ t)
    (h₁ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Ψ (dΨ t) (Icc 0 T) t)
    (h₂ : ∀ t ∈ Icc 0 T, HasDerivWithinAt dΨ (d₂Ψ t) (Icc 0 T) t)
    (hc : ContinuousOn d₂Ψ (Icc 0 T))
    (e₀ : Ψ 0 = 0) (e₁ : Ψ T = 0) (j₀ : dΨ 0 = 0) (j₁ : dΨ T = 0) :
    ρ * (∫ t in Icc 0 T, ⟪Y t,d₂Ψ t⟫) +
      2*(Real.pi*a*radialMass 2 J)*(∫ t in Icc 0 T, ∫ x in U, ⟪gradient (Φ t) x,Γ t x⟫) =
      ∫ t in Icc 0 T, ⟪load t,Ψ t⟫ := by
  obtain ⟨B,_,hB⟩ := physical_total H hj hJ hU hb hv h₀ hρ hload hD hd hm hi hi'
  have he (t) (h : t ∈ Icc 0 T) (n) : stored U J f (δ n) (X n t) ≤ B := by
    refine (physical_compare H.toPotential hj hJ hU hb (hD n) (hd n) (X n t)).1.trans ?_
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (hB n t h)
  have hq := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one 0
  refine pairedLimit (M := 4*a*(2*B) + 2*(∫ y, insideCost U M y
    ∂(bondMeasure 2 1 J).prod volume)) (G := fun t => ∫ x in U, ⟪gradient (Φ t) x,Γ t x⟫)
    hρ hT hload hm ha hB hi hx hc h₁ h₂ e₀ e₁ j₀ j₁ ?_ ?_
  · intro n t h
    exact physical_probe_bound H hj hJ hU hb hd (he t h) (fun n => (hm n).gradient t h)
      (hφ t h) (hs t h) (hΨ t h) hq (hM t h) n
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
  exact physical_probe_limit H hj hJ hU hb hD hd ht (he t h) (fun n => (hm n).gradient t h)
    (hφ t h) (hk t h) (hs t h) (hΨ t h) hq (hx t h) (hg t h) (hmean t h)

#print axioms wave_by_curves

end NonLocalLib.Application.P18.ScalarSections
