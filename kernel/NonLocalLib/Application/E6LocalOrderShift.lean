module

public import NonLocalLib.Application.E6VariationResults
public import NonLocalLib.Application.E6ContinueShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation covariance in the energy space at each fractional order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

def move (z : E) (u : E → ℝ) := fun a => u (a-z)

theorem lift_move (hp : Lift (bond E σ) u P) (z : E) :
    ∃ G, Lift (bond E σ) (move z u) G := by
  have hm : Measurable (move z u) := hp.meas.comp (measurable_id.sub measurable_const)
  have hi := (Density.translation (Density.square hp).1 z).1
  have hk : MemLp (inc (move z u)) 2 (bond E σ) :=
    (memLp_two_iff_integrable_sq
      ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).aestronglyMeasurable).mpr hi
  exact ⟨_,hm,hk.coeFn_toLp⟩

theorem pair_eq (hp : Lift (bond E σ) u P) (hq : Lift (bond E σ) v Q) :
    Integrable (fun t => inc u t * inc v t) (bond E σ) ∧
    ⟪P,Q⟫ = ∫ t, inc u t * inc v t ∂bond E σ := by
  have e : (fun t => ⟪P t,Q t⟫) =ᵐ[bond E σ] fun t => inc u t * inc v t := by
    filter_upwards [hp.rep,hq.rep] with t hx hy
    rw [Real.inner_apply,hx,hy,mul_comm]
  exact ⟨(L2.integrable_inner (𝕜:=ℝ) P Q).congr e,(L2.inner_def _ _).trans (integral_congr_ae e)⟩

theorem pair_move {G W : Energy (bond E σ)} (hp : Lift (bond E σ) u P)
    (hg : Lift (bond E σ) (move z u) G) (hq : Lift (bond E σ) v Q)
    (hw : Lift (bond E σ) (move (-z) v) W) : ⟪G,Q⟫ = ⟪P,W⟫ := by
  obtain ⟨hi,he⟩ := pair_eq hp hw
  rw [(pair_eq hg hq).2,he,← (Density.translation hi z).2]
  apply integral_congr_ae
  filter_upwards with t
  simp only [inc,move,Prod.fst_sub,Prod.snd_sub,sub_neg_eq_add,sub_add_cancel]

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
