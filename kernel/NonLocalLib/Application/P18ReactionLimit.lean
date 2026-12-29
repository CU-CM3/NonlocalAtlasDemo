module
public import NonLocalLib.Application.P18InteriorTest
public import NonLocalLib.Kernel.ProbeUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Uniform force domination and the limiting physical reaction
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

theorem physical_probe_bound (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n)
    (he : ∀ n, stored U J f (δ n) (z n) ≤ B)
    {g : ℕ → SliceField U ℝ}
    (hdiff : ∀ n, HasFDerivAt (physicalEnergy U (D n) J f (δ n)) (innerSL ℝ (g n)) (z n))
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ U)
    {ψ : SliceField U ℝ} (htest : ⇑ψ =ᵐ[volume.restrict U] φ)
    (hq : ‖q‖ = 1)
    (hM : ∀ x, ‖gradient φ x‖ ≤ M) (n : ℕ) :
    |⟪g n,ψ⟫| ≤ 4*a*(2*B) + 2*(∫ y, insideCost U M y ∂(bondMeasure 2 1 J).prod volume) := by
  let k := sample (hd 0) hj hJ
  let : IsFiniteMeasure (bondMeasure 2 1 J) := weight_finite 2 zero_le_one
    (radial_bound k) fun r hr => (radial_data k r hr).2
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have ha := ambient_bound H.toPotential hj (radial_data k) hU hb hd he
  have hf := quadratic_force (transverse 2) H hd (fun n => zero_meas hU _) ha n
  have h : (∫ y, forceAt (transverse 2) p (δ n) (zeroOutside (z n)) y *
      probe q radius (δ n) φ y ∂(bondMeasure 2 1 J).prod (volume.restrict (D n))) =
      ∫ y, forceAt (transverse 2) p (δ n) (zeroOutside (z n)) y *
      chord (transverse 2) (δ n) φ y ∂(bondMeasure 2 1 J).prod (volume.restrict (D n)) :=
    integral_congr_ae (.of_forall fun y => (chord_probe (δ n) φ q y).symm)
  rw [physical_probe H hj hJ hU (hd n) (hdiff n) hs htest q,h]
  exact test_budget (transverse 2) hU.measurableSet hs (test_chord_bound hq hφ hM (hd n)) hf _

theorem physical_probe_limit (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (he : ∀ n, stored U J f (δ n) (z n) ≤ B)
    {g : ℕ → SliceField U ℝ}
    (hdiff : ∀ n, HasFDerivAt (physicalEnergy U (D n) J f (δ n)) (innerSL ℝ (g n)) (z n))
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    {ψ : SliceField U ℝ} (htest : ⇑ψ =ᵐ[volume.restrict U] φ)
    (hq : ‖q‖ = 1)
    (hx : Tendsto z atTop (𝓝 v))
    (hg : radialMass 2 J ≠ 0 → MemLp G 2 (volume.restrict U))
    (hmean : meanGradient U v G) :
    Tendsto (fun n => ⟪g n,ψ⟫) atTop
      (𝓝 (2*(Real.pi*a*radialMass 2 J)*(∫ x in U, ⟪gradient φ x,G x⟫))) := by
  have h : pairLimit U J p a δ z G φ q radius := by
    by_cases h : radialMass 2 J = 0
    · exact zero_mass_pair hj hJ h _ _ _ _ _ _ _ _
    exact plane_pair H hj hJ hU hb hd he ht hx (hg h) hmean hφ hk hs hq radius_meas
      fun ξ hξ => ⟨radius_pos ξ,hξ⟩
  unfold pairLimit at h
  refine h.congr' ?_
  filter_upwards [interior_test H hj hJ hU hb hD hd ht he hdiff hφ hk hs htest hq] with n hn
  exact hn.symm

#print axioms physical_probe_bound
#print axioms physical_probe_limit

end NonLocalLib.Application.P18.ScalarSections
