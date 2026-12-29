module
public import NonLocalLib.Application.P19ChosenForce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · A family of solutions realizing prescribed macroscopic data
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
open NonLocalLib.Application.P19.Calibration

-- claim: P19-t5-2@2
/-- Choose one constitutive law and one bound first. For every vanishing
positive horizon sequence, produce solutions of the bond equation. As
in Hypothesis 5.1 the uniform displacement bound remains an assumption.
The resulting fracture budget has exactly the prescribed coefficients. -/
theorem prescribed_flows [NeZero d] (hd : d = k+1) (hk : 0 < k)
    (dim : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) (hl : ThinLayer U B)
    {μ G : ℝ} (hμ : 0 < μ) (hG : 0 < G)
    (s : Deformation k U (⇑u₀)) (hfin : specified s μ G < ∞)
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T)) (hT : 0 ≤ T) (v₀ : SliceField U (Body d)) :
    ∃ (f : ℝ → ℝ) (a β : ℝ) (p : Profile) (C : ℝ), 0 < C ∧
      Material cutoff f 1 a β ∧ (∀ r, p.value r = f (r^2)) ∧
      a * radialMass d cutoff / (d+2:ℝ) = μ ∧
      2 * omega k / omega d * β * radialMass d cutoff = G ∧
    ∀ (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n), Tendsto δ atTop (𝓝 0) →
    ∃ X V : ℕ → ℝ → SliceField U (Body d), (∀ n,
      NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
        (Cohesive.gradient dim (unitBond (hδ n)) hU.measurableSet p) u₀ v₀ (X n) (V n)) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M) →
      ∃ (y : ℝ → SliceField U (Body d)) (φ : ℕ → ℕ), StrictMono φ ∧
        ContinuousOn y (Icc 0 T) ∧ TendstoUniformlyOn (X ∘ φ) y atTop (Icc 0 T) ∧
        y 0 = u₀ ∧ (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          ‖y t₂ - y t₁‖ ≤ √(2 * C / ρ) * |t₂ - t₁|) ∧
        ∀ t ∈ Icc 0 T, (∀ᵐ z ∂volume.restrict U, ‖y t z‖ ≤ M) ∧
          ∃ sₜ : Deformation k U (⇑(y t)), specified sₜ μ G < ∞ ∧
            (specified sₜ μ G).toReal ≤ C := by
  obtain ⟨f,a,β,p,L,hin,_,hp,⟨K,hK⟩,_,he,hg⟩ := calibrated d k hμ hG
  have eq {w : Body d → Body d} (sw : Deformation k U w) :
      fractureEnergy sw (axes d) a β cutoff = specified sw μ G := by
    rw [fractureEnergy,he,hg,specified]
  obtain ⟨C,hC,h⟩ := uniform_fracture hd hk L hin hU hb hl s
    ((eq s).trans_lt hfin) dim hp hρ hload hT v₀
  refine ⟨f,a,β,p,C,hC,L,hp,he,hg,?_⟩
  intro δ hδ ht
  obtain ⟨X,V,hx⟩ := profile_flows dim hU hρ hT hload hK u₀ v₀ hδ
  refine ⟨X,V,hx,?_⟩
  intro M hM hm
  simpa only [eq] using
    h (fun n => unitBond (hδ n)) X V M (fun _ => rfl) hx ht hM hm

#print axioms prescribed_flows

end NonLocalLib.Application.P19.IntegralGeometry
