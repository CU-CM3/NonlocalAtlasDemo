module
public import NonLocalLib.Application.P18StressIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Theorem 3.4 with every iterated integral accounted for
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
/-- At the continuous displacement limit of Theorem 3.1 the motion of
(2.9) satisfies (3.10) for every joint compact C² test. Each of the three
spatial integrals exists for every time and each iterated integral is finite.
The statement covers S = univ for (1.13), S = U for the precise variation
of (1.5), and does not need Hypotheses 3.2–3.4 on failed neighborhoods. -/
theorem wave_integrals (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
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
    (hc : ContinuousOn Y (Icc 0 T))
    {F : ℝ × Body 2 → ℝ} (hF : ContDiff ℝ 2 F) (hk : HasCompactSupport F)
    (hs : tsupport F ⊆ Ioo 0 T ×ˢ U) :
    weakBalance Y load Γ ρ (2*(Real.pi*a*radialMass 2 J)) T F := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h₁ := hF.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have h₂ := temporal_cont (temporal_smooth hF)
  have h₂' := temporal_compact (temporal_compact hk)
  refine ⟨?_,sections_integrable h₂ h₂' hc,?_,sections_integrable hF.continuous hk hload,?_⟩
  · intro t h
    refine ⟨section_integrable _ h₂ h₂' t,?_,section_integrable _ hF.continuous hk t⟩
    by_cases hr : radialMass 2 J = 0
    · simp [hr]
    exact (bulk_integrable (grad_mem (section_regular h₁ t) (section_compact hk t) U)
      (hg t h hr)).const_mul _
  · simp only [integral_const_mul]
    exact stress_integrable H hj hJ hU hb hv h₀ hT' hρ hload hD hd hS hm hi hi' ht hx hg hmean hF hk hs
  simp only [integral_const_mul]
  exact distributional_wave H hj hJ hU hb hv h₀ hT' hρ hload hD hd hS hm hi hi' ht hx hg hmean hF hk hs

#print axioms wave_integrals

end NonLocalLib.Application.P18.ScalarSections
