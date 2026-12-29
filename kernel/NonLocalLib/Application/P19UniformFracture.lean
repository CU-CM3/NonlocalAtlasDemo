module
public import NonLocalLib.Application.P19UniformFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Uniform convergence and the bounded-energy conclusion of (5.6)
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

-- claim: P19-t5-2@2
/-- From the actual force, common data and the displacement bound one
can also extract the uniform limit in this estimate. The subsequence
is fixed before choosing time. The initial position passes to the
limit. This result makes no assertion about the derivative at zero. -/
theorem uniform_fracture [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hl : ThinLayer U B)
    (s : Deformation k U (⇑u₀)) (hfin : fractureEnergy s (axes d) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T)) (hT : 0 ≤ T) (v₀ : SliceField U (Body d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → Radial) (X V : ℕ → ℝ → SliceField U (Body d))
      (M : ℝ), (∀ n, (g n).J = W) →
      (∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
        (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n)) →
      Tendsto (fun n => (g n).ε) atTop (𝓝 0) → 0 ≤ M →
      (∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M) →
      ∃ (y : ℝ → SliceField U (Body d)) (φ : ℕ → ℕ), StrictMono φ ∧
        ContinuousOn y (Icc 0 T) ∧ TendstoUniformlyOn (X ∘ φ) y atTop (Icc 0 T) ∧
        y 0 = u₀ ∧ (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          ‖y t₂ - y t₁‖ ≤ √(2 * C / ρ) * |t₂ - t₁|) ∧
        ∀ t ∈ Icc 0 T, (∀ᵐ z ∂volume.restrict U, ‖y t z‖ ≤ M) ∧
          ∃ sₜ : Deformation k U (⇑(y t)), fractureEnergy sₜ (axes d) a β W < ∞ ∧
            (fractureEnergy sₜ (axes d) a β W).toReal ≤ C := by
  obtain ⟨R,hR,h⟩ := time_from_layer hd hk L hin hU hb hl s hfin dim hp hρ hload v₀
  refine ⟨R,hR,?_⟩
  intro g X V M hg hs hdl hM hX
  have he := fun n => h (g n) (hg n) _ _ (hs n)
  obtain ⟨y,φ,hφ,c,hy,h₀,hl⟩ := compact_from_body L hin hU hb dim hρ hT hs hdl hM hX hR he
  refine ⟨y,φ,hφ,c,hy,h₀,hl,fun t ht => ?_⟩
  obtain ⟨hz,st,hf,_,ht'⟩ := all_time_lower hd hk L hin hU hb
    (g := g ∘ φ) (X := X ∘ φ) (y := y) (hdl.comp hφ.tendsto_atTop)
    hM (fun n => hX (φ n)) (fun _ ht => hy.tendsto_at ht) (C := R)
    (fun n t ht => (he (φ n) t ht).1) t ht
  exact ⟨hz,st,hf,ht'⟩

#print axioms uniform_fracture

end NonLocalLib.Application.P19.IntegralGeometry
