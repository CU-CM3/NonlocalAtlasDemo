module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7RestrictedProfile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The conserved mean, the Rayleigh bound and a sharp uniform asymptotic
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
open Real Module

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open Jump.Square ProfileFlow
variable {U : Set X} {d : X → ℝ} {b : ℝ}

variable [Nontrivial X]

def Neumann (J : X → ℝ) (U : Set X) (A : Mass U →L[ℝ] Mass U) :=
  ∀ f, ∀ᵐ x ∂volume.restrict U, A f x = ∫ y in U, J (x-y) * (f y - f x)

def MassLaw (U : Set X) (A : Mass U →L[ℝ] Mass U) :=
  ∀ u, ∃ v, Mild A u v ∧ (∀ w, Mild A u w → EqOn w v (Ici 0)) ∧
    ∀ t, 0 ≤ t → (∫ x in U, v t x) = ∫ x in U, u x

def Lifted (U : Set X) [IsFiniteMeasure (volume.restrict U)] (u : SquareData U)
    (A : Mass U →L[ℝ] Mass U) (v : ℝ → SquareData U) :=
  ∀ w, Mild A (forget (volume.restrict U) u) w →
    ∀ t, 0 ≤ t → (⇑(v t)) =ᵐ[volume.restrict U] (⇑(w t))

-- claim: A7-t3@2
/-- Theorem 3. The endpoint is selected by the projection on the
integral eigenspace. The loss relative to the variational exponent
controls the uniform asymptotic, including its exact linear coefficient. -/
theorem neumann_law (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hJ : Continuous J) (hn : ∀ x, 0 ≤ J x) (he : ∀ z, J (-z) = J z) :
    letI := finite_volume hb
    (∀ x ∈ U, 0 ≤ excess J U x) ∧
    ∃ A : Mass U →L[ℝ] Mass U, Neumann J U A ∧ MassLaw U A ∧
      ∀ u : SquareData U, ∃ v, Lifted U u A v ∧ CenteredLaw J U u v := by
  let _ := finite_volume hb
  obtain ⟨k,hk,hs⟩ := restricted_rate hU hb hJ he
  refine ⟨fun x hx => sub_nonneg.mpr (Sixth.rate_floor hU hb hJ hn he x hx),
    Jump.generator k k _,?_,fun u => ⟨_,evolves _ _,fun _ hw => hw.unique,
      fun _ ht => Jump.mass k k hs u ht⟩,fun u => ?_⟩
  · intro f
    filter_upwards [ae_restrict_mem hU.measurableSet,Jump.act_ae k k f] with x hx heq
    change Jump.act k k f x = _
    rw [heq,Interaction.net]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    rw [Jump.transfer,hk x hx y hy,mul_sub]
  obtain ⟨v,hv,hl⟩ := restricted_profile hU hb hne hJ hn he hk hs u
  refine ⟨v,fun w hw t ht => ?_,hl⟩
  rw [hw.unique ht,← hv t ht]
  exact (forget_ae (v t)).symm

#print axioms neumann_law

end NonLocalLib.Application.A7.Fifth
