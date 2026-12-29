module
public import NonLocalLib.Application.P19StressDensity
public import NonLocalLib.Kernel.TimeLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Weak Navier equation with explicit inertia, Lamé work and load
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

/-- Each term of the balance is locally integrable, including the
separate iterated integrals. The test vector is not required to split
into a spatial and a temporal factor. -/
def interiorBalance (D : Set (Body d)) (y load : ℝ → SliceField U (Body d))
    (G : ℝ → Body d → Body d →L[ℝ] Body d) (W : ℝ → ℝ)
    (a ρ T : ℝ) (F : ℝ × Body d → Body d) : Prop :=
  (∀ t ∈ Icc 0 T,
    IntegrableOn (fun x => ⟪y t x,temporal (temporal F) (t,x)⟫) D ∧
    IntegrableOn (fun x => elasticPair (axes d) (G t x) (fderiv ℝ (sectionAt F t) x)) D ∧
    IntegrableOn (fun x => ⟪load t x,F (t,x)⟫) D) ∧
  IntegrableOn (fun t => ∫ x in D, ⟪y t x,temporal (temporal F) (t,x)⟫) (Icc 0 T) ∧
  IntegrableOn (fun t => stressWork D W a (G t) (sectionAt F t)) (Icc 0 T) ∧
  IntegrableOn (fun t => ∫ x in D, ⟪load t x,F (t,x)⟫) (Icc 0 T) ∧
  ρ * (∫ t in Icc 0 T, ∫ x in D, ⟪y t x,temporal (temporal F) (t,x)⟫) +
    2 * (a * radialMass d W / (d+2:ℝ)) *
      (∫ t in Icc 0 T, ∫ x in D, elasticPair (axes d) (G t x) (fderiv ℝ (sectionAt F t) x)) =
    ∫ t in Icc 0 T, ∫ x in D, ⟪load t x,F (t,x)⟫

-- claim: P19-t5-4@2
/-- Interior balance for an arbitrary converging sequence with a
uniform bound on the physical energy and finite Griffith limit.
The factor on the Lamé term is twice that of (5.14), computed directly
from the derivative of the profile and the fourth angular moment. -/
theorem navier_interior [NeZero d] (hd : d = k+1)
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
    (hc : ContinuousOn y (Icc 0 T)) (hF : ContDiff ℝ 2 F) (hk : HasCompactSupport F)
    (hs : tsupport F ⊆ Ioo 0 T ×ˢ D) :
    interiorBalance D y load G W a ρ T F := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h₁ := hF.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have h₂ := temporal_cont (temporal_smooth hF)
  have hk₂ := temporal_compact (temporal_compact hk)
  have hs₂ := (temporal_supp (temporal F)).trans ((temporal_supp F).trans hs)
  have hi := vector_terms h₂ hk₂ hc
  have hj := vector_terms hF.continuous hk hload
  obtain ⟨hσ,h⟩ := vector_wave hd R H hin hU hb hD hsub dim hp hρ hload hT hJ hm ht hC he hy hg hF hk hs
  simp_rw [section_inner_local hsub hs₂] at hi h
  simp_rw [section_inner_local hsub hs] at hj h
  refine ⟨?_,hi,hσ,hj,?_⟩
  · intro t ht
    refine ⟨vector_term_integrable hsub _ h₂ hk₂ t,?_,
      vector_term_integrable hsub _ hF.continuous hk t⟩
    obtain ⟨s,he',h'⟩ := hg t ht
    rw [h']
    exact spatial_work s R hin hb hsub he' (section_regular h₁ t) (section_compact hk t)
  simpa only [stressWork,integral_const_mul] using h

#print axioms navier_interior

end NonLocalLib.Application.P19.IntegralGeometry
