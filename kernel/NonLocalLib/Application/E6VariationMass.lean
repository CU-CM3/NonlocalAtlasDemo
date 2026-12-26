module

public import NonLocalLib.Application.E6VariationIdentify
public import NonLocalLib.Application.E6Elliptic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Restoring global L¹ control for signed data

A nonnegative integrable sequence converging pointwise almost everywhere
and preserving its mass converges in L¹. For signed data, apply this fact
to the solution with absolute initial data and to its difference from the
signed solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

namespace Variation
open Metric
variable {s d r₀ : ℝ} {S M H : ℕ → ℝ} {v : ℕ → E → ℝ}

variable {R : ℕ → Resolver (volume : Measure E)} {u y : bounded (volume : Measure E)}

omit [Nontrivial E] in
theorem no_loss (hi : ∀ n, Integrable (v n)) (hw : Integrable w)
    (hn : ∀ n, ∀ᵐ x, 0 ≤ v n x) (hm : ∀ n, (∫ x, v n x) = ∫ x, w x)
    (hc : ∀ᵐ x, Tendsto (fun n => v n x) atTop (𝓝 (w x))) :
    Tendsto (fun n => ∫ x, |v n x - w x|) atTop (𝓝 0) := by
  have h₀ : ∀ᵐ x, 0 ≤ w x := by
    filter_upwards [hc,ae_all_iff.mpr hn] with x hx hx'
    exact ge_of_tendsto hx (Eventually.of_forall hx')
  have hmin (n : ℕ) : Integrable (fun x => min (v n x) (w x)) := (hi n).inf hw
  have H : Tendsto (fun n => ∫ x, min (v n x) (w x)) atTop (𝓝 (∫ x, w x)) := by
    apply tendsto_integral_of_dominated_convergence w
      (fun n => (hmin n).aestronglyMeasurable) hw
    · intro n
      filter_upwards [hn n,h₀] with x hx hy
      change ‖min (v n x) (w x)‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hx hy)]
      exact min_le_right _ _
    filter_upwards [hc] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := w x))
  have he (n : ℕ) : ∫ x, |v n x-w x| =
      (∫ x, w x) + (∫ x, w x) - 2 * ∫ x, min (v n x) (w x) := by
    have h₁ : (fun x => |v n x-w x|) = fun x => v n x+w x - 2 * min (v n x) (w x) := by
      funext x
      rcases le_total (v n x) (w x) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
      rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
    have hsum : Integrable (fun x => v n x + w x) := (hi n).add hw
    rw [h₁,integral_sub hsum ((hmin n).const_mul _),
      integral_add (hi n) hw,integral_const_mul,hm]
  simp_rw [he]
  simpa only [two_mul,sub_self] using
    (tendsto_const_nhds (x := (∫ x, w x)+(∫ x, w x))).sub (H.const_mul 2)

omit [Nontrivial E] in
theorem envelope (u : bounded (volume : Measure E)) :
    ∃ y : bounded (volume : Measure E), ∀ᵐ x, 0 ≤ y.val x ∧ u.val x ≤ y.val x := by
  let v := fun x => |u.val x|
  have hi : Integrable v := (L1.integrable_coeFn u.val).abs
  let z := hi.toL1 v
  have he : (z : E → ℝ) =ᵐ[volume] v := hi.coeFn_toL1
  have hz : z ∈ bounded volume := by
    obtain ⟨B,_,hb⟩ := E6StepMoment.bound u
    apply memLp_top_of_bound (Lp.stronglyMeasurable _).aestronglyMeasurable B
    filter_upwards [he,hb] with x hx hx'
    rw [hx,Real.norm_eq_abs,show v x = |u.val x| by rfl,abs_abs]
    exact hx'
  refine ⟨⟨z,hz⟩,?_⟩
  filter_upwards [he] with x hx
  rw [hx]
  exact ⟨abs_nonneg _,le_abs_self _⟩

theorem System.majorant (t : System m σ h J)
    (hy : ∀ᵐ x, 0 ≤ y.val x ∧ u.val x ≤ y.val x) :
    ∀ᵐ x, 0 ≤ (J h y).val x ∧ (J h u).val x ≤ (J h y).val x := by
  obtain ⟨_,hp⟩ := t.stationary h t.length u
  obtain ⟨_,hq⟩ := t.stationary h t.length y
  have hu := L1.integrable_coeFn u.val
  have hv := L1.integrable_coeFn y.val
  have hn := E6Elliptic.nonnegative t.power t.length hv hq (hy.mono fun _ h => h.1)
  have hz := (OrderGap.ordered hu hv).mpr (hy.mono fun _ h => h.2)
  exact hn.and ((OrderGap.ordered hp.finite hq.finite).mp (le_antisymm
    ((hp.gap hq t.power t.length hu hv).trans_eq hz) (OrderGap.nonnegative _ _ _)))

theorem System.mass (t : System m σ h J) (u : bounded (volume : Measure E)) :
    (∫ x, (J h u).val x) = ∫ x, u.val x :=
  mass_step t.order t.power t.lower t.stationary t.length u

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
