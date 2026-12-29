module
public import NonLocalLib.Application.P19ExteriorWork
public import NonLocalLib.Application.P19Vanishing
public import NonLocalLib.Application.P19Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior work inequality from a boundary condition on the initial displacement alone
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

open NonLocalLib.Application.P18P19.BondFlow
open NonLocalLib.Kernel.Trajectory
variable {k : Radial} {p : Profile} {dim : 2 ≤ d}

variable {ρ T : ℝ} {load dload u : ℝ → SliceField U (Body d)}
  {u₀ v₀ : SliceField U (Body d)}
  {X V A B : ℕ → ℝ → SliceField U (Body d)}
  {W : ℝ → Body d → Body d}

theorem bounded_trajectories (hU : IsOpen U) (hM : 0 ≤ M)
    (hu : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (u t)))
    (hbd : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M) :
    ∃ W : ℝ → Body d → Body d, ∀ t ∈ Icc 0 T, BoundedVersion (u t) (W t) M := by
  have hv (t : ℝ) : ∃ w, t ∈ Icc 0 T → BoundedVersion (u t) w M := by
    by_cases ht : t ∈ Icc 0 T
    · have hf : u t ∈ P19Recovery.bounded univ M :=
        (P19Recovery.bounded_closed isClosed_univ _).mem_of_tendsto (hu t ht)
          (Eventually.of_forall fun n => ⟨mem_univ _,hbd n t ht⟩)
      obtain ⟨v,hv⟩ := has_version hU hM hf.2
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h => (ht h).elim⟩
  exact ⟨fun t => (hv t).choose,fun t => (hv t).choose_spec⟩

-- claim: P19-t5-3@2
/-- Interior work estimate from classical cohesive solutions and
the uniform displacement bound. The decay condition concerns only
the initial field. It removes the initial excess. No trace control
is imposed on later states. Convexity is used at time zero, and the
target is the interior section energy prior to the SBD area formula. -/
theorem trace_work (L : Material J f K a b) (hq : ‖q‖ = 1) (dim : 2 ≤ d)
    {k : ℕ → Radial} (hp : ∀ r, p.value r = f (r^2)) (hk : ∀ n, (k n).J = J)
    (hρ : 0 < ρ) (hT : 0 ≤ T) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hload : ∀ t ∈ Icc 0 T, HasDerivWithinAt load (dload t) (Icc 0 T) t)
    (hder : ContinuousOn dload (Icc 0 T))
    (hdl : Tendsto (fun n => (k n).ε) atTop (𝓝 0))
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (k n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hu : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (u t)))
    (hM : 0 ≤ M) (h₀ : BoundedVersion u₀ w M)
    (hbd : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M)
    (hc : Convex ℝ U) {G : Body d → ℝ} (hG : IntegrableOn G U)
    (hg : ∀ᵐ y ∂volume.restrict U, 0 ≤ G y) (hex : ExitControl U w G)
    (hfin : price hq U J a b w ≠ ∞) :
    ∃ W : ℝ → Body d → Body d,
    (∀ t ∈ Icc 0 T, BoundedVersion (u t) (W t) M) ∧
    (∀ t ∈ Icc 0 T, price hq U J a b (W t) < ∞) ∧
    ∃ z : NonLocalLib.Kernel.Trajectory.Path T (SliceField U (Body d)),
      (∀ ψ dψ : ℝ → SliceField U (Body d), ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t, dψ t⟫)) ∧
      ∀ᵐ t ∂time T, (price hq U J a b (W t)).toReal + ρ / 2 * ‖z t‖ ^ 2 - ⟪load t, u t⟫ ≤
        (price hq U J a b w).toReal + ρ / 2 * ‖v₀‖ ^ 2 - ⟪load 0, u₀⟫ -
          ∫ s in (0 : ℝ)..t, ⟪dload s, u s⟫ := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (SliceField U (Body d)) := inferInstance
  obtain ⟨W,hW⟩ := bounded_trajectories hU hM hu hbd
  have hm := fun n => Cohesive.motion dim hU.measurableSet hρ (hs n)
  have he (n) (v : SliceField U (Body d)) := force_price L hq dim hp (hk n) hU v
  refine ⟨W,hW,price_work (G := fun t => price hq U J a b (W t))
    hρ hT hload hder hm (fun n => (hs n).1) (fun n => (hs n).2.1) ?_ hfin hu ?_⟩
  · exact (vanishing_price L hq hU hb (fun n => (k n).radius) hdl hM h₀ hc hG hg hex).2.congr'
      (.of_forall fun n => (he n _).symm)
  intro t ht
  simp_rw [he]
  exact force_lower L hq hU hb (fun n => (k n).radius) hdl hM (hW t ht) (hu t ht)

#print axioms bounded_trajectories
#print axioms trace_work

end NonLocalLib.Application.P19Slicing
