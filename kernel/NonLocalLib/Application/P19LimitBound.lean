module
public import NonLocalLib.Application.P19TimeLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · the uniform bound for limit dynamics with an explicit geometric scope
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
/-- Version of (5.6) with an inner-layer estimate and positive influence.
The same real constant works for every vanishing sequence, every bounded
family solving the equation with these data, every strong limit and every
time, including the endpoints. No condition on the limit strain is used. -/
theorem dynamic_fracture [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hl : ThinLayer U B)
    (s : Deformation k U (⇑u₀)) (hfin : fractureEnergy s (axes d) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T)) (v₀ : SliceField U (Body d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → Radial) (X V : ℕ → ℝ → SliceField U (Body d))
      (y : ℝ → SliceField U (Body d)) (M : ℝ), (∀ n, (g n).J = W) →
      (∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
        (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n)) →
      Tendsto (fun n => (g n).ε) atTop (𝓝 0) → 0 ≤ M →
      (∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M) →
      (∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (y t))) →
      ∀ t ∈ Icc 0 T, (∀ᵐ z ∂volume.restrict U, ‖y t z‖ ≤ M) ∧
        ∃ sₜ : Deformation k U (⇑(y t)), fractureEnergy sₜ (axes d) a β W < ∞ ∧
          (fractureEnergy sₜ (axes d) a β W).toReal ≤ C := by
  obtain ⟨R,hR,h⟩ := time_from_layer hd hk L hin hU hb hl s hfin dim hp hρ hload v₀
  refine ⟨R,hR,?_⟩
  intro g X V y M hg hs hdl hM hX hy t ht
  obtain ⟨hz,st,hf,_,he⟩ := all_time_lower hd hk L hin hU hb hdl hM hX hy
    (C := R) (fun n t ht => (h (g n) (hg n) _ _ (hs n) t ht).1) t ht
  exact ⟨hz,st,hf,he⟩

/-- All bounded open convex bodies satisfy the layer condition. The
initial displacement need not vanish near the boundary. -/
theorem convex_dynamic_fracture [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hc : Convex ℝ U)
    (s : Deformation k U (⇑u₀)) (hfin : fractureEnergy s (axes d) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T)) (v₀ : SliceField U (Body d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → Radial) (X V : ℕ → ℝ → SliceField U (Body d))
      (y : ℝ → SliceField U (Body d)) (M : ℝ), (∀ n, (g n).J = W) →
      (∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
        (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n)) →
      Tendsto (fun n => (g n).ε) atTop (𝓝 0) → 0 ≤ M →
      (∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M) →
      (∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (y t))) →
      ∀ t ∈ Icc 0 T, (∀ᵐ z ∂volume.restrict U, ‖y t z‖ ≤ M) ∧
        ∃ sₜ : Deformation k U (⇑(y t)), fractureEnergy sₜ (axes d) a β W < ∞ ∧
          (fractureEnergy sₜ (axes d) a β W).toReal ≤ C := by
  obtain ⟨B, hl⟩ := convex_thin hU hc hb
  exact dynamic_fracture hd hk L hin hU hb hl s hfin dim hp hρ hload v₀

#print axioms dynamic_fracture
#print axioms convex_dynamic_fracture

end NonLocalLib.Application.P19.IntegralGeometry
