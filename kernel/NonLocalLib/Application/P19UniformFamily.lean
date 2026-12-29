module
public import NonLocalLib.Application.P19LimitBound
public import NonLocalLib.Application.P19SpaceCompact
public import NonLocalLib.Kernel.TrajectoryCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · One uniform subsequence, with the energy estimate at every time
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

/-- A uniform bound on both energies supplies spatial compactness for
the actual solutions along any horizon sequence tending to zero. -/
theorem compact_from_body [NeZero d] (L : Material W f K a β)
    (hin : 0 < ballInfluence d W) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (dim : 2 ≤ d) (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hdl : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M)
    (hc : 0 < C) (h : ∀ n, ∀ t ∈ Icc 0 T, Horizon.PD (g n).ε W f (X n t) ≤ C ∧
      NonLocalLib.Kernel.Trajectory.total ρ (Cohesive.potential dim (g n) p) (X n) (V n) t ≤ C) :
    ∃ (y : ℝ → SliceField U (Body d)) (φ : ℕ → ℕ), StrictMono φ ∧
      ContinuousOn y (Icc 0 T) ∧ TendstoUniformlyOn (X ∘ φ) y atTop (Icc 0 T) ∧
      y 0 = u₀ ∧ ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        ‖y t₂ - y t₁‖ ≤ √(2 * C / ρ) * |t₂ - t₁| := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hm := fun n => Cohesive.motion dim hU.measurableSet hρ (hs n)
  have ha (t) (ht : t ∈ Icc 0 T) : IsCompact (closure (range fun n => X n t)) :=
    Horizon.physical_compact hU.measurableSet L.cohesive (L.influence d) hin
      (fun n => (g n).radius) hdl hc (fun n => (h n t ht).1) hM (fun n => hX n t ht)
  obtain ⟨y,φ,hφ,c,hy,h₀,_,he⟩ := compact_data hρ hT hm
    (fun n t ht => (h n t ht).2) ha (fun n => (hs n).1) isClosed_univ
    (fun _ _ _ => mem_univ _)
  exact ⟨y,φ,hφ,c,hy,h₀,he⟩

#print axioms compact_from_body

end NonLocalLib.Application.P19.IntegralGeometry
