module
public import NonLocalLib.Application.P19InitialLayerFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · from the equation to a uniform Griffith bound at every time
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

/-- Interior estimate at all times along any one converging family.
The bound also gives the sharp lower comparison on the chosen sequence. -/
theorem all_time_lower [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hdl : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M)
    (hy : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (y t)))
    (hC : ∀ n, ∀ t ∈ Icc 0 T, Horizon.PD (g n).ε W f (X n t) ≤ C) :
    ∀ t ∈ Icc 0 T, (∀ᵐ z ∂volume.restrict U, ‖y t z‖ ≤ M) ∧
      ∃ sₜ : Deformation k U (⇑(y t)), fractureEnergy sₜ (axes d) a β W < ∞ ∧
        (fractureEnergy sₜ (axes d) a β W).toReal ≤
          liminf (fun n => Horizon.PD (g n).ε W f (X n t)) atTop ∧
        (fractureEnergy sₜ (axes d) a β W).toReal ≤ C := by
  intro t ht
  have hs := fun n => hC n t ht
  obtain ⟨hz,s,he⟩ := physical_lower hd hk L hin hU hb (fun n => (g n).radius)
    hdl (hy t ht) hM (fun n => hX n t ht) hs
  obtain ⟨hf,hr⟩ := real_energy (fun n => pd_nonnegative L hU hb (g n).radius _) hs he
  have hu := he.trans ((liminf_le_limsup (by isBoundedDefault)
    (by isBoundedDefault)).trans (limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hs n))))
  have hnn := (pd_nonnegative L hU hb (g 0).radius _).trans (hs 0)
  exact ⟨hz,s,hf,hr,ENNReal.toReal_le_of_le_ofReal hnn hu⟩

#print axioms all_time_lower

end NonLocalLib.Application.P19.IntegralGeometry
