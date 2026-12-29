module
public import NonLocalLib.Kernel.WorkFromPrices
public import NonLocalLib.Application.P19GradientPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Work and the price of zero extension for a classical cohesive flow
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

-- claim: P19-t5-3@2
/-- The a.e. work bound of (5.11), here with the larger-window
sliced energy of the zero extension. The motion is for the explicit
bond gradient and all its orientations. Common initial data, finite
initial price and strong displacement convergence are inputs.
Neither convexity nor an exchange of a lower limit and a time
integral is needed. Interior Griffith identification is separate. -/
theorem exterior_work (L : Material J f K a b) (hq : ‖q‖ = 1) (dim : 2 ≤ d)
    {k : ℕ → Radial} (hp : ∀ r, p.value r = f (r^2)) (hk : ∀ n, (k n).J = J)
    (hρ : 0 < ρ) (hT : 0 ≤ T) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hload : ∀ t ∈ Icc 0 T, HasDerivWithinAt load (dload t) (Icc 0 T) t)
    (hder : ContinuousOn dload (Icc 0 T))
    (hdl : Tendsto (fun n => (k n).ε) atTop (𝓝 0))
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (k n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hu : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (u t)))
    (hM : 0 ≤ M) (h₀ : BoundedVersion u₀ w M)
    (hlim : ∀ t ∈ Icc 0 T, BoundedVersion (u t) (W t) M)
    (hfin : price hq O J a b w ≠ ∞) :
    (∀ t ∈ Icc 0 T, price hq O J a b (W t) < ∞) ∧
    ∃ z : NonLocalLib.Kernel.Trajectory.Path T (SliceField U (Body d)),
      (∀ ψ dψ : ℝ → SliceField U (Body d), ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t, dψ t⟫)) ∧
      ∀ᵐ t ∂time T, (price hq O J a b (W t)).toReal + ρ / 2 * ‖z t‖ ^ 2 - ⟪load t, u t⟫ ≤
        (price hq O J a b w).toReal + ρ / 2 * ‖v₀‖ ^ 2 - ⟪load 0, u₀⟫ -
          ∫ s in (0 : ℝ)..t, ⟪dload s, u s⟫ := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (SliceField U (Body d)) := inferInstance
  have hm := fun n => Cohesive.motion dim hU.measurableSet hρ (hs n)
  have he (n) (v : SliceField U (Body d)) := force_price L hq dim hp (hk n) hU v
  refine price_work (G := fun t => price hq O J a b (W t))
    hρ hT hload hder hm (fun n => (hs n).1) (fun n => (hs n).2.1) ?_ hfin hu ?_
  · exact (outer_limit L hq hU hb hO hB (fun n => (k n).radius) hdl hM h₀ hi).congr'
      (.of_forall fun n => (he n _).symm)
  intro t ht
  simp_rw [he]
  exact outer_lower L hq hU hO hB (fun n => (k n).radius) hdl hM (hlim t ht) (hu t ht)

#print axioms exterior_work

end NonLocalLib.Application.P19Slicing
