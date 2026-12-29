module
public import NonLocalLib.Application.P19TraceWork
public import NonLocalLib.Application.P19PriceCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction of the interior work estimate to one initial comparison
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

-- claim: P19-t5-3@1
/-- Reduce the spatial requirement in (5.11) to a single equality
of section prices at the initial field. The observation window is
arbitrary subject to containing the closure. The equality is an
explicit premise, not part of the displacement bound. Later fields
can have nonzero traces, and the body need not be convex. -/
theorem initial_comparison (L : Material J f K a b) (hq : ‖q‖ = 1) (dim : 2 ≤ d)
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
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hi₀ : price hq O J a b w = price hq U J a b w)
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
  obtain ⟨W,hW⟩ := bounded_trajectories hU hM hu hbd
  have hfin' : price hq O J a b w ≠ ∞ := by rwa [hi₀]
  obtain ⟨hF,z,hz,he⟩ := exterior_work L hq dim hp hk hρ hT hU hb hO hB hi
    hload hder hdl hs hu hM h₀ hW hfin'
  have hle (t) (ht : t ∈ Icc 0 T) :=
    compare_windows L hq hU hb hO hB (fun n => (k n).radius) hdl hM (hW t ht) hi
  refine ⟨W,hW,fun t ht => (hle t ht).trans_lt (hF t ht),z,hz,?_⟩
  rw [hi₀] at he
  filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t h ht
  have hk' := ENNReal.toReal_mono (hF t ht).ne (hle t ht)
  exact (sub_le_sub (add_le_add hk' le_rfl) le_rfl).trans h

#print axioms initial_comparison

end NonLocalLib.Application.P19Slicing
