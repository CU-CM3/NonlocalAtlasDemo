module

public import NonLocalLib.Application.E6VariationMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Strong convergence of resolvents for signed data

The same argument applies at the admissible critical exponent. In that
case the mass theorem is essential to prevent escape at infinity.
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

theorem Sequence.signed (t : Sequence m σ h J M S H R)
    (hy : ∀ᵐ x, 0 ≤ y.val x ∧ u.val x ≤ y.val x)
    (hu₁ : ∀ᵐ x, Tendsto (fun n => states R H u n x) atTop (𝓝 ((J h u).val x)))
    (hy₁ : ∀ᵐ x, Tendsto (fun n => states R H y n x) atTop (𝓝 ((J h y).val x))) :
    Tendsto (fun n => (R n (H n) u).val) atTop (𝓝 (J h u).val) := by
  let A := states R H y
  let X := states R H u
  let a := ((J h y).val : E → ℝ)
  let b := ((J h u).val : E → ℝ)
  have hA (n : ℕ) : Integrable (A n) := L1.integrable_coeFn _
  have hX (n : ℕ) : Integrable (X n) := L1.integrable_coeFn _
  have ha : Integrable a := L1.integrable_coeFn _
  have hb : Integrable b := L1.integrable_coeFn _
  have hM (n : ℕ) := (t.term n).majorant hy
  have h₁ := no_loss hA ha (fun n => (hM n).mono fun _ hx => hx.1)
    (fun n => ((t.term n).mass y).trans (t.limit.mass y).symm) hy₁
  have h₂ : Tendsto (fun n => ∫ x, |(A n - X n) x - (a-b) x|) atTop (𝓝 0) := by
    apply no_loss (fun n => (hA n).sub (hX n)) (ha.sub hb)
      (fun n => (hM n).mono fun _ hx => sub_nonneg.mpr hx.2)
    · intro n
      simp only [Pi.sub_apply]
      rw [integral_sub (hA n) (hX n),integral_sub ha hb]
      exact congrArg₂ (· - ·) (((t.term n).mass y).trans (t.limit.mass y).symm)
        (((t.term n).mass u).trans (t.limit.mass u).symm)
    filter_upwards [hy₁,hu₁] with x hx hx'
    exact hx.sub hx'
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := h₁.add h₂
  rw [zero_add] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  refine Eventually.of_forall fun n => ?_
  have hi : Integrable (fun x => |A n x-a x|) := ((hA n).sub ha).abs
  have hj : Integrable (fun x => |(A n-X n) x-(a-b) x|) :=
    (((hA n).sub (hX n)).sub (ha.sub hb)).abs
  rw [E6EulerComparison.dist_eq,OrderGap.distance,← integral_add hi hj]
  apply integral_mono ((hX n).sub hb).abs
    (((hA n).sub ha).abs.add (((hA n).sub (hX n)).sub (ha.sub hb)).abs)
  intro x
  change |X n x - b x| ≤ |A n x - a x| + |(A n x - X n x) - (a x - b x)|
  rw [show X n x - b x = (A n x - a x)-((A n x - X n x)-(a x - b x)) by ring]
  exact abs_sub _ _

theorem Sequence.resolvents (t : Sequence m σ h J M S H R)
    (u : bounded (volume : Measure E)) :
    Tendsto (fun n => (R n (H n) u).val) atTop (𝓝 (J h u).val) := by
  obtain ⟨y,hy⟩ := envelope u
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra bad
  have hf : ∃ᶠ n in atTop, ¬dist (R n (H n) u).val (J h u).val < ε := by
    exact not_eventually.mp bad
  obtain ⟨l,hl,hbad⟩ := subseq_forall_of_frequently
    (x := fun n : ℕ => n) (p := fun n => ¬dist (R n (H n) u).val (J h u).val < ε)
    tendsto_id hf
  have t' : Sequence m σ h J (M ∘ l) (S ∘ l) (H ∘ l) (R ∘ l) :=
    ⟨t.limit,fun n => t.term (l n),t.exponents.comp hl,t.orders.comp hl,t.lengths.comp hl⟩
  obtain ⟨j,hj,hu⟩ := t'.pointwise u
  obtain ⟨k,hk,hy'⟩ := (t'.subseq hj).pointwise y
  have ht := ((t'.subseq hj).subseq hk).signed hy
    (hu.mono fun _ hx => hx.comp hk.tendsto_atTop) hy'
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact hbad (j (k n)) hn

#print axioms Sequence.resolvents

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
