module
public import NonLocalLib.Application.P19VectorCurves
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Space-time vector tests compactly supported in the interior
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

theorem vector_wave [NeZero d] (hd : d = k+1)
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
    (hF : ContDiff ℝ 2 F) (hk : HasCompactSupport F)
    (hs : tsupport F ⊆ Ioo 0 T ×ˢ D) :
    IntegrableOn (fun t => stressWork D W a (G t) (sectionAt F t)) (Icc 0 T) ∧
    ρ * (∫ t in Icc 0 T, ∫ x in U, ⟪y t x,temporal (temporal F) (t,x)⟫) +
      (∫ t in Icc 0 T, stressWork D W a (G t) (sectionAt F t)) =
      ∫ t in Icc 0 T, ∫ x in U, ⟪load t x,F (t,x)⟫ := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h₁ := hF.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have h₂ := temporal_smooth hF
  have hk' := temporal_compact hk
  have hk'' := temporal_compact hk'
  have hs' := (temporal_supp F).trans hs
  obtain ⟨M,hM⟩ := section_op h₁ hk
  have hc := slice_cont (curve_rep U (temporal_cont h₂) hk'')
    (hk''.uniformContinuous_of_continuous (temporal_cont h₂))
  have hsub' := prod_mono (Subset.refl (Ioo (0:ℝ) T)) hsub
  have h := vector_curves hd R H hin hU hb hD hsub dim hp hρ hload hT hJ hm ht hC he hy hg
    (fun t _ => section_regular h₁ t) (fun t _ => section_compact hk t)
    (fun t _ => section_inside hs t) (fun t _ => hM t)
    (fun t _ => curve_rep U hF.continuous hk t)
    (fun t _ => (curve_deriv h₁ hk t).hasDerivWithinAt)
    (fun t _ => (curve_deriv h₂ hk' t).hasDerivWithinAt) hc.continuousOn
    (curve_zero U _ hk 0 (by simp) (hs.trans hsub'))
    (curve_zero U _ hk T (by simp) (hs.trans hsub'))
    (curve_zero U _ hk' 0 (by simp) (hs'.trans hsub'))
    (curve_zero U _ hk' T (by simp) (hs'.trans hsub'))
  simp only [section_inner_vector] at h
  exact h

#print axioms vector_wave

end NonLocalLib.Application.P19.IntegralGeometry
