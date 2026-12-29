module
public import NonLocalLib.Application.P18WaveProbes
public import NonLocalLib.Kernel.TimeSection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Theorem 3.4 for arbitrary space-time tests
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
open NonLocalLib.Kernel.TimeProbes

-- claim: P18-t3-4@1
/-- Equation (3.10) in distributions on the open space-time cylinder.
Use the actual equation (2.9) for 0 < t ≤ T. The displacement, its approximate
gradient and the finite bulk term are as in Theorem 3.1. For arbitrary
compactly supported C² tests the second derivative in time passes to the
test, and the divergence acts on the approximate gradient. No separation
into products or assumptions about convergence of the bad sets are needed. -/
theorem distributional_wave (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT' : 0 < T) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hS : ∀ n, MeasurableSet (D n))
    (hm : ∀ n, Evolution ρ T load (D n) J p (δ n) (X n) (V n) (A n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (ht : Tendsto δ atTop (𝓝 0))
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (Y t)))
    (hg : ∀ t ∈ Icc 0 T, radialMass 2 J ≠ 0 → MemLp (Γ t) 2 (volume.restrict U))
    (hmean : ∀ t ∈ Icc 0 T, meanGradient U (Y t) (Γ t))
    {F : ℝ × Body 2 → ℝ} (hF : ContDiff ℝ 2 F) (hk : HasCompactSupport F)
    (hs : tsupport F ⊆ Ioo 0 T ×ˢ U) :
    ρ * (∫ t in Icc 0 T, ∫ x in U, Y t x * temporal (temporal F) (t,x)) +
      2*(Real.pi*a*radialMass 2 J) *
        (∫ t in Icc 0 T, ∫ x in U, ⟪gradient (sectionAt F t) x,Γ t x⟫) =
      ∫ t in Icc 0 T, ∫ x in U, load t x * F (t,x) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h₁ := hF.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have h₂ := temporal_smooth hF
  have hk' := temporal_compact hk
  have hk'' := temporal_compact hk'
  have hs' := (temporal_supp F).trans hs
  obtain ⟨M,hM⟩ := section_bound h₁ hk
  have hc := slice_cont (curve_rep U (temporal_cont h₂) hk'')
    (hk''.uniformContinuous_of_continuous (temporal_cont h₂))
  have h := wave_by_curves H hj hJ hU hb hv h₀ hρ hload hD hd
    (fun n => (hm n).motion hT' hload hU (hS n) H hj hJ (hd n)) hi hi' hT'.le ht
    (fun n => (hm n).continuous) hx hg hmean
    (fun t _ => section_regular h₁ t) (fun t _ => section_compact hk t)
    (fun t _ => section_inside hs t) (fun t _ => hM t)
    (fun t _ => curve_rep U hF.continuous hk t)
    (fun t _ => (curve_deriv h₁ hk t).hasDerivWithinAt)
    (fun t _ => (curve_deriv h₂ hk' t).hasDerivWithinAt) hc.continuousOn
    (curve_zero U _ hk 0 (by simp) hs) (curve_zero U _ hk T (by simp) hs)
    (curve_zero U _ hk' 0 (by simp) hs') (curve_zero U _ hk' T (by simp) hs')
  simp only [section_inner] at h
  exact h

#print axioms distributional_wave

end NonLocalLib.Application.P18.ScalarSections
