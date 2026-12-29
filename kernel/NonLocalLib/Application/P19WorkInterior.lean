module
public import NonLocalLib.Application.P19ChargedWork
public import NonLocalLib.Application.P19InitialTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The interior work inequality with an initial zero mean trace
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

-- claim: P19-t5-3@2
/-- The interior formula (5.11) follows if the initial interior trace
vanishes in the mean. This condition is imposed only at the initial time.
The inequality retains the weak velocity and the load derivative. -/
theorem work_zero_trace [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hl : ThinLayer U B) (hinit : lefm k U (⇑u₀) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2)) (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hload : ∀ t ∈ Icc 0 T, HasDerivWithinAt load (dload t) (Icc 0 T) t)
    (hder : ContinuousOn dload (Icc 0 T))
    (hg : ∀ n, (g n).J = W)
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hdl : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M)
    (hy : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (y t)))
    (htr : zeroMeanTrace k u₀) :
    (∀ t ∈ Icc 0 T, lefm k U (⇑(y t)) a β W < ∞) ∧
    ∃ z : NonLocalLib.Kernel.Trajectory.Path T (SliceField U (Body d)), velocityOf T y z ∧
      ∀ᵐ t ∂time T, (lefm k U (⇑(y t)) a β W).toReal + ρ / 2 * ‖z t‖ ^ 2 - ⟪load t, y t⟫ ≤
        (lefm k U (⇑u₀) a β W).toReal + ρ / 2 * ‖v₀‖ ^ 2 - ⟪load 0, u₀⟫ -
          ∫ s in (0 : ℝ)..t, ⟪dload s, y s⟫ := by
  obtain ⟨_,hf,z,hz,h⟩ := charged_work hd hk L hin hU hb hl hinit dim hp hρ hT
    hload hder hg hs hdl hM hX hy
  have he (t : ℝ) : lefm k U (⇑(y t)) a β W ≤ charged k (y t) a β W := le_self_add
  refine ⟨fun t ht => (he t).trans_lt (hf t ht),z,hz,?_⟩
  have h₀ : charged k u₀ a β W = lefm k U (⇑u₀) a β W := by
    rw [charged,zero_charge_of_trace hU hb htr,add_zero]
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with t ht ht'
  rw [h₀] at ht
  exact le_trans (sub_le_sub (add_le_add
    (ENNReal.toReal_mono (hf t ht').ne (he t)) le_rfl) le_rfl) ht

#print axioms work_zero_trace

end NonLocalLib.Application.P19.IntegralGeometry
