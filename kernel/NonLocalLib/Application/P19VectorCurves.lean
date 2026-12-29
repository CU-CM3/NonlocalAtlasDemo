module
public import NonLocalLib.Application.P19GradientLimit
public import NonLocalLib.Kernel.PairedLimit
public import NonLocalLib.Kernel.TimeIntegrability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The distributional balance along a moving interior vector test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
variable {x u₀ v₀ : SliceField U (Body d)} {ρ T B C : ℝ} {load dload y : ℝ → SliceField U (Body d)}
variable {l : Radial} {p : Profile} {g : ℕ → Radial} {X V : ℕ → ℝ → SliceField U (Body d)}
open NonLocalLib.Kernel.BondPassage
variable {ξ : Body d} {L : Body d → ℝ} {μ : Measure (Body d)}
    {φ : Body d → Body d} {df : ℝ → ℝ}
variable {z : ℕ → SliceField U (Body d)} {t : ℝ}
open NonLocalLib.Kernel.TimeProbes
variable {Ψ dΨ d₂Ψ : ℝ → SliceField U (Body d)} {Φ : ℝ → Body d → Body d}
  {G : ℝ → Body d → Body d →L[ℝ] Body d} {F : ℝ × Body d → Body d}

theorem vector_curves [NeZero d] (hd : d = k+1)
    (R : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hD : IsOpen D) (hsub : D ⊆ U)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T)) (hT : 0 ≤ T)
    (hJ : ∀ n, (g n).J = W)
    (hm : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (ht : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hC : 0 ≤ C)
    (he : ∀ n, ∀ t ∈ Icc 0 T, Horizon.PD (g n).ε W f (X n t) ≤ C ∧
        NonLocalLib.Kernel.Trajectory.total ρ (Cohesive.potential dim (g n) p) (X n) (V n) t ≤ C)
    (hy : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (y t)))
    (hg : ∀ t ∈ Icc 0 T, ∃ s : Deformation k U (⇑(y t)),
      fractureEnergy s (axes d) a β W < ∞ ∧ G t = s.strain)
    (hφ : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (Φ t))
    (hk : ∀ t ∈ Icc 0 T, HasCompactSupport (Φ t))
    (hs : ∀ t ∈ Icc 0 T, tsupport (Φ t) ⊆ D)
    (hM : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (Φ t) x‖ ≤ M)
    (hΨ : ∀ t ∈ Icc 0 T, ⇑(Ψ t) =ᵐ[volume.restrict U] Φ t)
    (h₁ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Ψ (dΨ t) (Icc 0 T) t)
    (h₂ : ∀ t ∈ Icc 0 T, HasDerivWithinAt dΨ (d₂Ψ t) (Icc 0 T) t)
    (hc : ContinuousOn d₂Ψ (Icc 0 T))
    (e₀ : Ψ 0 = 0) (e₁ : Ψ T = 0) (j₀ : dΨ 0 = 0) (j₁ : dΨ T = 0) :
    IntegrableOn (fun t => stressWork D W a (G t) (Φ t)) (Icc 0 T) ∧
    ρ * (∫ t in Icc 0 T, ⟪y t,d₂Ψ t⟫) + (∫ t in Icc 0 T, stressWork D W a (G t) (Φ t)) =
      ∫ t in Icc 0 T, ⟪load t,Ψ t⟫ := by
  have hq := (axes d).norm_eq_one 0
  let g₀ (n : ℕ) (t : ℝ) := Cohesive.gradient dim (g n) hU.measurableSet p (X n t)
  let A (t : ℝ) := stressWork D W a (G t) (Φ t)
  have hB (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) :
      |⟪g₀ n t,Ψ t⟫| ≤ 4*a*(2*C) + 2*(∫ y, insideCost U M y
        ∂(bondMeasure d (normalization d) W).prod volume) :=
    gradient_budget dim R H hp hU hb hq hJ hC (z := fun n => X n t)
      (fun n => (he n t h).1) (hφ t h) ((hs t h).trans hsub) (hM t h) (hΨ t h) n
  have hL (t : ℝ) (h : t ∈ Icc 0 T) :
      Tendsto (fun n => ⟪g₀ n t,Ψ t⟫) atTop (𝓝 (A t)) := by
    obtain ⟨s,hfin,hs'⟩ := hg t h
    unfold A
    rw [hs']
    exact gradient_limit dim s hd R H hin hp hU hb hD hsub hq hJ ht (z := fun n => X n t)
      (fun n => (he n t h).1) (hy t h) hfin (hφ t h) (hk t h) (hs t h) (hΨ t h)
  have hmot := fun n => Cohesive.motion dim hU.measurableSet hρ (hm n)
  have ha := fun n => (hm n).2.2.2.2
  have hgr (n : ℕ) : ContinuousOn (g₀ n) (Icc 0 T) := by
    refine (hload.sub ((ha n).const_smul ρ)).congr ?_
    intro t _
    change g₀ n t = load t - ρ • (ρ⁻¹ • (load t - g₀ n t))
    rw [smul_inv_smul₀ hρ.ne',sub_sub_cancel]
  have hψ : ContinuousOn Ψ (Icc 0 T) := fun t h => (h₁ t h).continuousWithinAt
  refine ⟨tested_integrable (fun n => (hgr n).inner (𝕜 := ℝ) hψ) hB hL,?_⟩
  have hlimit : ∀ᵐ t ∂NonLocalLib.Kernel.Trajectory.time T,
      Tendsto (fun n => ⟪g₀ n t,Ψ t⟫) atTop (𝓝 (1*A t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    rw [one_mul]
    exact hL t h
  simpa only [one_mul] using pairedLimit (κ := 1) (G := A) hρ hT hload hmot ha
    (fun n t h => (he n t h).2) (fun n => (hm n).1) hy hc h₁ h₂ e₀ e₁ j₀ j₁ hB hlimit

#print axioms vector_curves

end NonLocalLib.Application.P19.IntegralGeometry
