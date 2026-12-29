module
public import NonLocalLib.Kernel.WorkFromPrices
public import NonLocalLib.Application.P19OuterLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Work inequality when the energy in the motion is based at interior centers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit
open scoped ENNReal
open NonLocalLib.Application.P19

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {f J : ℝ → ℝ} {a b M K ε : ℝ} {δ : ℕ → ℝ}
variable {x : SliceField U (Body d)} {w : Body d → Body d}

open NonLocalLib.Kernel.Trajectory
variable {ρ T : ℝ} {load dload u : ℝ → SliceField U (Body d)}
  {u₀ v₀ : SliceField U (Body d)}
  {X V A B : ℕ → ℝ → SliceField U (Body d)}
  {W : ℝ → Body d → Body d}

-- claim: P19-t5-3@2
/-- An implication at the energy level. Assuming classical motion
for the actual interior-start energy (1.3), the work estimate holds
with a spatially computed sliced price. Convexity is used on the
initial field. This leaves separate the choice of force generating
the motion and the treatment of boundary traces. -/
theorem center_work (L : Material J f K a b) (hq : ‖q‖ = 1)
    (hρ : 0 < ρ) (hT : 0 ≤ T) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hload : ∀ t ∈ Icc 0 T, HasDerivWithinAt load (dload t) (Icc 0 T) t)
    (hder : ContinuousOn dload (Icc 0 T))
    (hc : Convex ℝ U) (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hm : ∀ n, Motion ρ T load (Horizon.PD (δ n) J f) (X n) (V n) (A n) (B n))
    (hx : ∀ n, X n 0 = u₀) (hv : ∀ n, V n 0 = v₀)
    (hu : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (u t)))
    (hM : 0 ≤ M) (h₀ : BoundedVersion u₀ w M)
    (hlim : ∀ t ∈ Icc 0 T, BoundedVersion (u t) (W t) M)
    (hfin : centerPrice hq U O J a b w ≠ ∞) :
    (∀ t ∈ Icc 0 T, centerPrice hq U O J a b (W t) < ∞) ∧
    ∃ z : NonLocalLib.Kernel.Trajectory.Path T (SliceField U (Body d)),
      (∀ ψ dψ : ℝ → SliceField U (Body d), ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t, dψ t⟫)) ∧
      ∀ᵐ t ∂time T, (centerPrice hq U O J a b (W t)).toReal + ρ / 2 * ‖z t‖ ^ 2 - ⟪load t, u t⟫ ≤
        (centerPrice hq U O J a b w).toReal + ρ / 2 * ‖v₀‖ ^ 2 - ⟪load 0, u₀⟫ -
          ∫ s in (0 : ℝ)..t, ⟪dload s, u s⟫ := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (SliceField U (Body d)) := inferInstance
  exact price_work (G := fun t => centerPrice hq U O J a b (W t))
    hρ hT hload hder hm hx hv (fixed_price L hq hU hb hO hB hd hdl hM h₀ hi hc)
    hfin hu (fun t ht => lower_price L hq hU hb hO hB hd hdl hM (hlim t ht) (hu t ht))

#print axioms center_work

end NonLocalLib.Application.P19Slicing
