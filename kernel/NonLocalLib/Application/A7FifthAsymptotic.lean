module

public import NonLocalLib.Application.A7FifthHeatProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Theorem 1, the coefficient in the large-time profile

With the Fourier convention of the article, the limit multiplier
is exp(-A |η|^a). The zero mode of the datum is its signed integral.
The L¹ norm can replace that coefficient for nonnegative data.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

def rescaled (J : X → ℝ) (a : ℝ) (u : State X) (t : ℝ) (x : X) :=
  t ^ ((finrank ℝ X:ℝ)/a) • density (loss J) (wave u) t (zoom a t • x)

def attractor (a A : ℝ) (x : X) := 𝓕⁻ (multiplier (X:=X) a (coefficientInCycles a A)) x

def Asymptotic (J : X → ℝ) (a A : ℝ) (u : State X) (m : ℝ) : Prop :=
  TendstoUniformly (rescaled J a u) (fun x => (m:ℂ) * attractor a A x) atTop

-- claim: A7-t1@1
/-- Theorem 1, p. 273. The uniform profile of the continuous
representative of the jump orbit has a signed coefficient. This
also recovers the printed profile when the datum is nonnegative.
The assumption about sign is used only in the last implication. -/
theorem signed_profile [Nontrivial X] (h : Law J) (ha : 0 < a) (hA : 0 < A)
    (g : angularExpansion J a A) {u : State X} (hu : Integrable (angular (⇑u))) :
    (∀ t, 0 ≤ t → density (loss J) (wave u) t =ᵐ[volume]
        complexify (⇑(evolve (rate h.integrable) u t))) ∧
      Asymptotic J a A u (∫ x, u x) ∧
      ((∀ᵐ x ∂volume, 0 ≤ u x) → Asymptotic J a A u ‖u‖) := by
  have hi := integrable_cycles hu
  have hc : 0 < coefficientInCycles a A := by unfold coefficientInCycles; positivity
  have hs : ∀ m : ℝ, wave u 0 = (m:ℂ) → Asymptotic J a A u m := by
    intro m hm
    rw [Asymptotic,Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (budgets h ha hc g.cycles hi).eventually (gt_mem_nhds hε)] with t ht hlt
    intro x
    rw [dist_comm,dist_eq_norm,← hm]
    exact (deviation h ha hc hi ht x).trans_lt hlt
  exact ⟨fun _ ht => jump_ae h ht hi,hs _ (mass_at_zero u),fun hn => hs _ (positive_mass hn)⟩

#print axioms signed_profile

end NonLocalLib.Application.A7.Fifth
