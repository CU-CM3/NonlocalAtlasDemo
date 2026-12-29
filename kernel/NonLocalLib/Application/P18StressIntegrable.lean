module
public import NonLocalLib.Application.P18DistributionalWave
public import NonLocalLib.Kernel.TimeIntegrability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Finite weak terms, including the weighted approximate strain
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

def weakBalance (Y load : ℝ → SliceField U ℝ) (Γ : ℝ → Body 2 → Body 2) (ρ κ T : ℝ)
    (F : ℝ × Body 2 → ℝ) : Prop :=
  let d₂ := temporal (temporal F)
  let I := fun t x => Y t x * d₂ (t,x)
  let E := fun t x => κ * ⟪gradient (sectionAt F t) x,Γ t x⟫
  let W := fun t x => load t x * F (t,x)
  (∀ t ∈ Icc 0 T, IntegrableOn (I t) U ∧ IntegrableOn (E t) U ∧ IntegrableOn (W t) U) ∧
  IntegrableOn (fun t => ∫ x in U, I t x) (Icc 0 T) ∧
  IntegrableOn (fun t => ∫ x in U, E t x) (Icc 0 T) ∧
  IntegrableOn (fun t => ∫ x in U, W t x) (Icc 0 T) ∧
  ρ * (∫ t in Icc 0 T, ∫ x in U, I t x) + (∫ t in Icc 0 T, ∫ x in U, E t x) =
    ∫ t in Icc 0 T, ∫ x in U, W t x

theorem stress_integrable (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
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
    IntegrableOn (fun t => 2*(Real.pi*a*radialMass 2 J) *
      ∫ x in U, ⟪gradient (sectionAt F t) x,Γ t x⟫) (Icc 0 T) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let r := fun n t => load t - ρ • A n t
  let ψ := curve U hF.continuous hk
  have hc : Continuous ψ :=
    slice_cont (curve_rep _ _ _) (hk.uniformContinuous_of_continuous hF.continuous)
  have ha (n) : ContinuousOn (r n) (Icc 0 T) :=
    hload.sub ((continuousOn_const (c := ρ)).smul (hm n).continuous)
  have hmo := fun n => (hm n).motion hT' hload hU (hS n) H hj hJ (hd n)
  have h₁ := hF.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  obtain ⟨M,hM⟩ := section_bound h₁ hk
  obtain ⟨B,_,hB⟩ := physical_control H hj hJ hU hb hv h₀ hρ hload hD hd hmo hi hi'
  have hq := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one 0
  refine tested_integrable (g := fun n t => ⟪r n t,ψ t⟫)
    (B := 4*a*(2*B) + 2*(∫ y, insideCost U M y ∂(bondMeasure 2 1 J).prod volume))
    (fun n => (ha n).inner hc.continuousOn) ?_ ?_
  · intro n t h
    exact physical_probe_bound H hj hJ hU hb hd (fun i => hB i t h)
      (fun i => (hmo i).gradient t h) (section_regular h₁ t) (section_inside hs t)
      (curve_rep _ _ _ t) hq (hM t) n
  intro t h
  exact physical_probe_limit H hj hJ hU hb hD hd ht (fun i => hB i t h)
    (fun i => (hmo i).gradient t h) (section_regular h₁ t) (section_compact hk t)
    (section_inside hs t) (curve_rep _ _ _ t) hq (hx t h) (hg t h) (hmean t h)

#print axioms stress_integrable

end NonLocalLib.Application.P18.ScalarSections
