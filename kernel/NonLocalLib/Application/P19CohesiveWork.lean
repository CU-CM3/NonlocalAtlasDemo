module
public import NonLocalLib.Application.P19AllAngular
public import NonLocalLib.Application.P19VectorDynamics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Pointwise work limits and one common constitutive law on the body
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

-- claim: P19-t6-7@2
/-- Given the physical flow and any displacement limit, choose its
finite-energy strain once. For every interior test, the two reference-ball
integrals have a bound uniform in horizon and time. Their pointwise limits
agree with the stress in the weak momentum equation, including the
factor from differentiating the squared argument of f. -/
theorem cohesive_work [NeZero d] (hd : d = k+1) (hk : 0 < k)
    (R : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hl : ThinLayer U B)
    (s : Deformation k U (⇑u₀)) (hfin : fractureEnergy s (axes d) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T)) (hT : 0 ≤ T)
    (hJ : ∀ n, (g n).J = W)
    (hm : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (ht : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M)
    (hc : ContinuousOn y (Icc 0 T))
    (hy : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (y t))) :
    ∃ G : ℝ → Body d → Body d →L[ℝ] Body d,
      (∀ t ∈ Icc 0 T, ∃ s : Deformation k U (⇑(y t)),
        fractureEnergy s (axes d) a β W < ∞ ∧ G t = s.strain) ∧
      solvesInterior U y load G W a ρ T ∧
      ∀ D : Set (Body d), IsOpen D → D ⊆ U → ∀ φ : Body d → Body d,
        ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D → ∀ (q : Body d) (hq : ‖q‖ = 1),
        workAtAllTimes D W df a T (fun n => (g n).ε) hq X G φ (fun _ => 1) ∧
        workAtAllTimes D W df a T (fun n => (g n).ε) hq X G φ radius := by
  obtain ⟨C,hC,h⟩ := time_from_layer hd hk R hin hU hb hl s hfin dim hp hρ hload v₀
  have he := fun n => h (g n) (hJ n) _ _ (hm n)
  have he' := fun n t ht => (he n t ht).1
  have hf := all_time_lower hd hk R hin hU hb ht hM hX hy he'
  have hfin' (t : ℝ) (h : t ∈ Icc 0 T) :
      ∃ s : Deformation k U (⇑(y t)), fractureEnergy s (axes d) a β W < ∞ := by
    obtain ⟨s,hs,_⟩ := (hf t h).2
    exact ⟨s,hs⟩
  obtain ⟨G,hg⟩ := select_strain hfin'
  refine ⟨G,hg,fun D hD hs F hF hK hS =>
    navier_interior hd R H hin hU hb hD hs dim hp hρ hload hT hJ hm ht hC.le he hy hg hc
      hF hK hS,?_⟩
  intro D hD hsu φ hφ hK hs q hq
  have hδ := fun n => (g n).radius
  exact ⟨all_angular hd R H hin hU hb hD hsu hq hδ ht he' hy hg hφ hK hs
      measurable_const (fun _ _ => ⟨one_pos,le_rfl⟩),
    all_angular hd R H hin hU hb hD hsu hq hδ ht he' hy hg hφ hK hs
      radius_meas (fun _ hr => ⟨radius_pos _,hr⟩)⟩

#print axioms cohesive_work

end NonLocalLib.Application.P19.IntegralGeometry
