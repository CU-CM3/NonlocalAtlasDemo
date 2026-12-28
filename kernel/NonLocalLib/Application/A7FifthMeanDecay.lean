module

public import NonLocalLib.Application.A7FifthNeumann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Mass and decay for the conservative flow

The same integral orbit enjoys uniqueness, mass conservation
and a decay bound for every square-integrable initial datum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Jump.Square
open scoped RealInnerProductSpace

-- claim: A7-t3@1
/-- Theorem 3, pp. 274–275. For the exact restricted generator of (8),
combine existence and conservation on all L¹ data with the estimate
at the variational exponent on L². Strict positivity of the exponent
and the uniform-norm clause are separate questions. -/
theorem neumann_mass_decay (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hn : U.Nonempty) (hJ : Continuous J) (he : ∀ z, J (-z) = J z) :
    letI := finite_volume hb
    ∃ A : Mass U →L[ℝ] Mass U,
      (∀ f, ∀ᵐ x ∂volume.restrict U,
        A f x = ∫ y in U, J (x-y) * (f y - f x)) ∧
      (∀ u, ∃ v, Mild A u v ∧ (∀ w, Mild A u w → EqOn w v (Ici 0)) ∧
        ∀ t, 0 ≤ t → (∫ x in U, v t x) = ∫ x in U, u x) ∧
      ∀ u : SquareData U, ∃ v : ℝ → SquareData U,
        (∀ t, 0 ≤ t → forget (volume.restrict U) (v t) =
          evolve A (forget (volume.restrict U) u) t) ∧
        ∀ t, 0 ≤ t → ‖v t - center u‖ ≤ Real.exp
          (-beta (volume.restrict U) (fun x y => J (x-y)) * t) * ‖u - center u‖ := by
  let _ := finite_volume hb
  have hp : (volume.restrict U).real univ ≠ 0 := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact (ENNReal.toReal_pos (hU.measure_pos volume hn).ne'
      (isFiniteMeasure_restrict.mp (finite_volume hb))).ne'
  obtain ⟨a,ha,hs⟩ := restricted_rate hU hb hJ he
  refine ⟨Jump.generator a a _,?_,fun u => ⟨_,evolves _ _,fun _ hw => hw.unique,
    fun _ ht => Jump.mass a a hs u ht⟩,fun u => ?_⟩
  · intro f
    filter_upwards [ae_restrict_mem hU.measurableSet,Jump.act_ae a a f] with x hx heq
    change Jump.act a a f x = _
    rw [heq,Interaction.net]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    rw [Jump.transfer,ha x hx y hy,mul_sub]
  rw [← same_gap hU a ha]
  exact square_decay a hs hp u

#print axioms neumann_mass_decay

end NonLocalLib.Application.A7.Fifth
