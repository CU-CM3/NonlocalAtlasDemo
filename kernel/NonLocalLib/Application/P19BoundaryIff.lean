module
public import NonLocalLib.Application.P19InteriorIff
public import NonLocalLib.Application.P19InitialTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Criteria for removing the surface price at the boundary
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

theorem charged_eq_iff [NeZero d] (k : ℕ) (x : SliceField U (Body d))
    (a β : ℝ) (W : ℝ → ℝ) :
    charged k x a β W = lefm k U (⇑x) a β W ↔
      lefm k U (⇑x) a β W = ∞ ∨ boundaryCost k U (zeroOutside x) β W = 0 := by
  unfold charged
  by_cases htop : lefm k U (⇑x) a β W = ∞
  · simp [htop]
  rw [or_iff_right htop]
  constructor
  · intro h
    exact le_antisymm ((ENNReal.add_le_add_iff_left htop).mp
      (h.le.trans (le_of_eq (add_zero _).symm))) bot_le
  intro h
  rw [h,add_zero]

-- claim: P19-t7-1@2
/-- A sharp criterion for (7.2) with the *interior* price on bounded
open bodies satisfying the layer bound. No convexity or line condition
is needed. A target with infinite LEFM is covered independently. -/
theorem interior_recovery_iff [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hl : ThinLayer U B) :
    (∃ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) ∧
      Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop
        (𝓝 (lefm k U (⇑x) a β W))) ↔
    lefm k U (⇑x) a β W = ∞ ∨ boundaryCost k U (zeroOutside x) β W = 0 := by
  have hq := (axes d).norm_eq_one 0
  obtain ⟨O,hO,hB,hi⟩ := surrounding hb
  rw [recover_extension hd hk hq L hin hU hb hO hB hi hδ ht hM hx,
    extension_identity hd hk hq L hin hU hb hO hB hi hl hM hx,charged_eq_iff]

-- claim: P19-t6-5@2
/-- A sharp criterion for the literal fixed-field target (6.33), with
all parameters retained. The boundary term must vanish at finite prices. -/
theorem interior_pointwise_iff [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hl : ThinLayer U B) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f x)) atTop
      (𝓝 (lefm k U (⇑x) a β W)) ↔
    lefm k U (⇑x) a β W = ∞ ∨ boundaryCost k U (zeroOutside x) β W = 0 := by
  have hq := (axes d).norm_eq_one 0
  obtain ⟨O,hO,hB,hi⟩ := surrounding hb
  rw [fixed_extension hd hk hq L hin hU hb hO hB hi hδ ht hM hx,
    extension_identity hd hk hq L hin hU hb hO hB hi hl hM hx,charged_eq_iff]

#print axioms charged_eq_iff
#print axioms interior_recovery_iff
#print axioms interior_pointwise_iff

end NonLocalLib.Application.P19.IntegralGeometry
