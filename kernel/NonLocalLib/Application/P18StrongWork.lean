module
public import NonLocalLib.Application.P18InitialDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Work and both initial data for the antiplane flow
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
variable {load : ℝ → SliceField U ℝ}
  {u₀ v₀ : SliceField U ℝ} {D : ℕ → Set (Body 2)}
  {X V A R : ℕ → ℝ → SliceField U ℝ}
variable {Y Ψ dΨ d₂Ψ : ℝ → SliceField U ℝ} {Φ : ℝ → Body 2 → ℝ}
  {Γ : ℝ → Body 2 → Body 2}
open NonLocalLib.Kernel.TimeProbes
variable {dload : ℝ → SliceField U ℝ}

-- claim: P18-t3-2@2
/-- The work inequality with the exact disk prices, together with
both initial conditions in the strong L² sense. Uniformly converging
subsequences may be reindexed before applying this result. -/
theorem antiplane_work (whole : Bool) (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT : 0 < T) (hρ : 0 < ρ)
    (hload : ∀ t ∈ Icc 0 T, HasDerivWithinAt load (dload t) (Icc 0 T) t)
    (hder : ContinuousOn dload (Icc 0 T)) (hd : ∀ n, 0 < δ n)
    (hm : ∀ n, Evolution ρ T load (origins whole U) J p (δ n) (X n) (V n) (A n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (ht : Tendsto δ atTop (𝓝 0)) (hr : 0 < radialMass 2 J)
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M)
    (hx : TendstoUniformlyOn X Y atTop (Icc 0 T)) :
    HasDerivWithinAt Y v₀ (Icc 0 T) 0 ∧ Y 0 = u₀ ∧
    (∀ t ∈ Icc 0 T, ∃ M, planarPrice whole (Y t) a b J M (diskLimit whole J f δ (Y t))) ∧
    ∃ z : ℝ → SliceField U ℝ, z 0 = v₀ ∧
      (∀ q : SliceField U ℝ, ContinuousOn (fun r => ⟪z r,q⟫) (Icc 0 T)) ∧
      (∀ ψ dψ : ℝ → SliceField U ℝ, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t,ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪Y t,dψ t⟫)) ∧
      ∀ t ∈ Icc 0 T,
        (∀ c < ‖z t‖^2, ∀ᶠ n in atTop, c < ‖V n t‖^2) ∧
        (diskLimit whole J f δ (Y t)).toReal + ρ / 2 * ‖z t‖ ^ 2 - ⟪load t,Y t⟫ ≤
          (diskLimit whole J f δ u₀).toReal + ρ / 2 * ‖v₀‖ ^ 2 - ⟪load 0,u₀⟫ -
            ∫ s in (0 : ℝ)..t, ⟪dload s,Y s⟫ := by
  have hc : ContinuousOn load (Icc 0 T) := fun t h => (hload t h).continuousWithinAt
  obtain ⟨M,hM,h⟩ := hbound 0 ⟨le_rfl,hT.le⟩
  have hx₀ := h 0
  rw [hi 0] at hx₀
  exact ⟨antiplane_initial whole H hj hJ hU hb hv h₀ hT hρ hc hd hm hi hi' ht hM hx₀
    (l := id) hx, disk_work whole H hj hJ hU hb hv h₀ hT hρ hload hder hd hm hi hi'
    ht hr hbound (fun _ h => hx.tendsto_at h)⟩

#print axioms antiplane_work

end NonLocalLib.Application.P18.ScalarSections
