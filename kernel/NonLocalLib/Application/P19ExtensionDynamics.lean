module
public import NonLocalLib.Application.P19Constitutive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Strong initial data and interior balance for any displacement limit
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

-- claim: P19-t5-4@2
/-- Any displacement limit with the extension condition in place of
boundary regularity. This implies both initial conditions strongly, the
interior wave balance with the factor from (6.51), and both step versions
of the angular stress limit at every time. -/
theorem extension_dynamics [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hf : ContDiffOn ℝ 1 f (Ici 0)) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ho : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hinit : lefm k O (zeroOutside u₀) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2)) (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hload : ContinuousOn load (Icc 0 T))
    (hg : ∀ n, (g n).J = W)
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hdl : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M)
    (hc : ContinuousOn y (Icc 0 T))
    (hy : TendstoUniformlyOn X y atTop (Icc 0 T)) :
    y 0 = u₀ ∧ HasDerivWithinAt y v₀ (Icc 0 T) 0 ∧
    ∃ G : ℝ → Body d → Body d →L[ℝ] Body d,
      (∀ t ∈ Icc 0 T, ∃ s : Deformation k U (⇑(y t)),
        fractureEnergy s (axes d) a β W < ∞ ∧ G t = s.strain) ∧
      solvesInterior U y load G W a ρ T ∧
      ∀ D : Set (Body d), IsOpen D → D ⊆ U → ∀ φ : Body d → Body d,
        ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D → ∀ (q : Body d) (hq : ‖q‖ = 1),
        workAtAllTimes D W (materialSlope f) a T (fun n => (g n).ε) hq X G φ (fun _ => 1) ∧
        workAtAllTimes D W (materialSlope f) a T (fun n => (g n).ε) hq X G φ radius := by
  obtain ⟨R,H,hp'⟩ := material_from_half_line L hf hp
  obtain ⟨C,hC,he⟩ := extension_family hd hk R hin hU hb ho hB hi hinit dim hp' hρ hT
    hload hg hs hM hX
  have h₀ : y 0 = u₀ := tendsto_nhds_unique
    (hy.tendsto_at (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩))
    (tendsto_const_nhds.congr' (.of_forall fun n => (hs n).1.symm))
  have hv := strong_initial hd hk R H hin hU hb ho hB hi hinit dim hp' hρ hT hload hg hs
    hdl hM hX (j := id) (y := y) hy
  have he' := fun n t ht => (he n t ht).1
  have hx (t : ℝ) (h : t ∈ Icc 0 T) := hy.tendsto_at h
  have hlow := all_time_lower hd hk R hin hU hb hdl hM hX hx he'
  have hfin (t : ℝ) (h : t ∈ Icc 0 T) :
      ∃ s : Deformation k U (⇑(y t)), fractureEnergy s (axes d) a β W < ∞ := by
    obtain ⟨s,hf',_⟩ := (hlow t h).2
    exact ⟨s,hf'⟩
  obtain ⟨G,hG⟩ := select_strain hfin
  refine ⟨h₀,hv,G,hG,fun D hD hsub F hF hK hS =>
    navier_interior hd R H hin hU hb hD hsub dim hp' hρ hload hT hg hs hdl hC.le he hx hG hc
      hF hK hS,?_⟩
  intro D hD hsu φ hφ hK hS q hq
  have hδ := fun n => (g n).radius
  exact ⟨all_angular hd R H hin hU hb hD hsu hq hδ hdl he' hx hG hφ hK hS
      measurable_const (fun _ _ => ⟨one_pos,le_rfl⟩),
    all_angular hd R H hin hU hb hD hsu hq hδ hdl he' hx hG hφ hK hS
      radius_meas (fun _ hr => ⟨radius_pos _,hr⟩)⟩

#print axioms extension_dynamics

end NonLocalLib.Application.P19.IntegralGeometry
