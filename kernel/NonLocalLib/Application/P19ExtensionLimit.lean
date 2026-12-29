module
public import NonLocalLib.Application.P19ExtensionDynamics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Bounded dynamics without boundary regularity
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

-- claim: P19-t5-2@2
/-- Alternative to the inner-layer criterion. Prepare the initial
zero extension, on any bounded open set containing the closure. No
boundary chart or trace regularity is needed. The approximation recovers
both initial data, including the strong L² right derivative at zero. -/
theorem extension_limit [NeZero d] (hd : d = k + 1) (hk : 0 < k)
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
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ (y : ℝ → SliceField U (Body d)) (φ : ℕ → ℕ), StrictMono φ ∧
        ContinuousOn y (Icc 0 T) ∧ TendstoUniformlyOn (X ∘ φ) y atTop (Icc 0 T) ∧
        y 0 = u₀ ∧ HasDerivWithinAt y v₀ (Icc 0 T) 0 ∧ (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          ‖y t₂ - y t₁‖ ≤ √(2 * C / ρ) * |t₂ - t₁|) ∧
        ∀ t ∈ Icc 0 T, (∀ᵐ z ∂volume.restrict U, ‖y t z‖ ≤ M) ∧
          ∃ sₜ : Deformation k U (⇑(y t)), fractureEnergy sₜ (axes d) a β W < ∞ ∧
            (fractureEnergy sₜ (axes d) a β W).toReal ≤ C := by
  obtain ⟨C,hC,h⟩ := extension_family hd hk L hin hU hb ho hB hi hinit dim hp
    hρ hT hload hg hs hM hX
  obtain ⟨y,φ,hφ,hc,hy,h₀,hl⟩ := compact_from_body L hin hU hb dim hρ hT hs hdl hM hX hC h
  obtain ⟨R,H,hp'⟩ := material_from_half_line L hf hp
  have hv := strong_initial hd hk R H hin hU hb ho hB hi hinit dim hp' hρ hT hload hg hs
    hdl hM hX hy
  refine ⟨C,hC,y,φ,hφ,hc,hy,h₀,hv,hl,fun t ht => ?_⟩
  obtain ⟨hz,st,hf',_,ht'⟩ := all_time_lower hd hk L hin hU hb
    (g := g ∘ φ) (X := X ∘ φ) (y := y) (hdl.comp hφ.tendsto_atTop)
    hM (fun n => hX (φ n)) (fun _ ht => hy.tendsto_at ht) (C := C)
    (fun n t ht => (h (φ n) t ht).1) t ht
  exact ⟨hz,st,hf',ht'⟩

#print axioms extension_limit

end NonLocalLib.Application.P19.IntegralGeometry
