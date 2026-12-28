module

public import NonLocalLib.Application.A7FifthRestricted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The suppressed-jump law

The loss term in (24) depends on position. Restricting the jump
kernel to the actual domain gives an antisymmetric transfer on
ordered pairs, so the resulting integral solution conserves mass.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}

-- claim: A7-t4-1@1
/-- Theorem 4.1, p. 286. For the integral equation (24), construct the
restricted jump operator from the spatial kernel, identify its action
on all inputs, prove uniqueness on the closed half-line and recover
the mass identity (25) at every nonnegative time. -/
theorem neumann_problem (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hJ : Continuous J) (he : ∀ z, J (-z) = J z) (u : Mass U) :
    ∃ A : Mass U →L[ℝ] Mass U,
      (∀ f, ∀ᵐ x ∂volume.restrict U,
        A f x = ∫ y in U, J (x-y) * (f y - f x)) ∧
      ∃ v, Mild A u v ∧ (∀ w, Mild A u w → EqOn w v (Ici 0)) ∧
        (∀ t, HasDerivAt v (A (v t)) t) ∧
        ∀ t, 0 ≤ t → (∫ x in U, v t x) = ∫ x in U, u x := by
  let _ := finite_volume hb
  obtain ⟨a,ha,hs⟩ := restricted_rate hU hb hJ he
  let A := Jump.generator a a (volume.restrict U)
  refine ⟨A,?_,_,evolves A u,fun _ hw => hw.unique,derivative A u,
    fun _ ht => Jump.mass a a hs u ht⟩
  intro f
  filter_upwards [ae_restrict_mem hU.measurableSet,Jump.act_ae a a f] with x hx heq
  change Jump.act a a f x = _
  rw [heq,Interaction.net]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
  rw [Jump.transfer,ha x hx y hy,mul_sub]

#print axioms neumann_problem

end NonLocalLib.Application.A7.Fifth
