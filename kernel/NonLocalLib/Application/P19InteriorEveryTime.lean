module
public import NonLocalLib.Application.P19PointwiseBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Interior energy at every time under an initial trace condition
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

-- claim: P19-t5-3@2
/-- Interior (5.11) on any bounded open domain, given bounded initial
physical potentials and zero initial mean trace. The trace is required
only for the initial field; the velocity is obtained from the motion. -/
theorem interior_at_every_time [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2)) (hρ : 0 < ρ) (hT : 0 < T)
    (hload : ∀ t ∈ Icc 0 T, HasDerivWithinAt load (dload t) (Icc 0 T) t)
    (hder : ContinuousOn dload (Icc 0 T))
    (hg : ∀ n, (g n).J = W)
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hdl : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M)
    (hy : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (y t)))
    (hinit : ∃ C : ℝ, ∀ n, Horizon.PD (g n).ε W f u₀ ≤ C)
    (htr : zeroMeanTrace k u₀) :
    y 0 = u₀ ∧
    (∀ t ∈ Icc 0 T, lefm k U (⇑(y t)) a β W < ∞) ∧
    ∃ z : ℝ → SliceField U (Body d), z 0 = v₀ ∧
      (∀ q : SliceField U (Body d), ContinuousOn (fun r => ⟪z r,q⟫) (Icc 0 T)) ∧
      (∀ ψ dψ : ℝ → SliceField U (Body d), ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t,ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪y t,dψ t⟫)) ∧
      ∀ t ∈ Icc 0 T,
        (∀ c < ‖z t‖^2, ∀ᶠ n in atTop, c < ‖V n t‖^2) ∧
        (lefm k U (⇑(y t)) a β W).toReal + ρ / 2 * ‖z t‖ ^ 2 - ⟪load t,y t⟫ ≤
          (lefm k U (⇑u₀) a β W).toReal + ρ / 2 * ‖v₀‖ ^ 2 - ⟪load 0,u₀⟫ -
            ∫ s in (0 : ℝ)..t, ⟪dload s,y s⟫ := by
  obtain ⟨O,ho,hB,hi⟩ := surrounding hb
  have hu₀ : ∀ᵐ z ∂volume.restrict U, ‖u₀ z‖ ≤ M := by
    have h := hX 0 0 ⟨le_rfl,hT.le⟩
    rwa [(hs 0).1] at h
  have hq : ‖axes d 0‖ = 1 := (axes d).norm_eq_one _
  have hi' := (initial_iff hd hk hq L hin hU hb ho hB hi
    (fun n => (g n).radius) hdl hM hu₀).mp hinit
  obtain ⟨h₀,_,hf,z,hz,hc,hw,h⟩ := pointwise_work hd hk L H hin hU hb ho hB hi hi'
    dim hp hρ hT hload hder hg hs hdl hM hX hy
  have he (t : ℝ) : lefm k U (⇑(y t)) a β W ≤ charged k (y t) a β W := le_self_add
  refine ⟨h₀,fun t ht => (he t).trans_lt (hf t ht),z,hz,hc,hw,?_⟩
  have hh : charged k u₀ a β W = lefm k U (⇑u₀) a β W := by
    rw [charged,zero_charge_of_trace hU hb htr,add_zero]
  intro t ht
  obtain ⟨hv,hw'⟩ := h t ht
  rw [hh] at hw'
  exact ⟨hv,le_trans (sub_le_sub (add_le_add
    (ENNReal.toReal_mono (hf t ht).ne (he t)) le_rfl) le_rfl) hw'⟩

#print axioms interior_at_every_time

end NonLocalLib.Application.P19.IntegralGeometry
