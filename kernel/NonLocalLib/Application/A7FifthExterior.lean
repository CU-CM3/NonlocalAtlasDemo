module

public import NonLocalLib.Application.A7FifthRestricted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Exterior killing on the actual spatial domain

The zero extension of a representative in L¹(Ω) has exactly the full
convolution of (19) on Ω. Neither positive definiteness nor a lower
bound for the jump kernel is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}

open A7Domain

theorem zero_extension (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hJ : Continuous J) (he : ∀ z, J (-z) = J z) :
    ∃ A : Mass U →L[ℝ] Mass U, ∀ f, ∀ᵐ x ∂volume.restrict U,
      A f x = (∫ y, J (x-y) * U.indicator (⇑f) y) - f x := by
  let _ := finite_volume hb
  obtain ⟨a,ha,_⟩ := restricted_rate hU hb hJ he
  refine ⟨killed a (volume.restrict U),fun f => ?_⟩
  filter_upwards [ae_restrict_mem hU.measurableSet,killed_ae a f] with x hx hg
  rw [hg]
  congr 1
  have hi : (fun y => J (x-y) * U.indicator (⇑f) y) =
      U.indicator (fun y => a.k x y * f y) := by
    ext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy,indicator_of_mem hy,ha x hx y hy]
    simp [hy]
  rw [hi,integral_indicator hU.measurableSet]

-- claim: A7-t3-1@1
/-- Theorem 3.1, pp. 282–283. Construct the zero-exterior convolution
generator on the restricted L¹ space, and obtain the unique integral
solution of (19) for every initial datum on the closed time half-line.
The measurable identity specifies the generator on every L¹ input. -/
theorem dirichlet_problem (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hJ : Continuous J) (he : ∀ z, J (-z) = J z) (u : Mass U) :
    ∃ A : Mass U →L[ℝ] Mass U,
      (∀ f, ∀ᵐ x ∂volume.restrict U,
        A f x = (∫ y, J (x-y) * U.indicator (⇑f) y) - f x) ∧
      ∃ v, Mild A u v ∧ (∀ w, Mild A u w → EqOn w v (Ici 0)) ∧
        ∀ t, HasDerivAt v (A (v t)) t := by
  obtain ⟨A,hA⟩ := zero_extension hU hb hJ he
  exact ⟨A,hA,_,evolves A u,fun _ hw => hw.unique,derivative A u⟩

#print axioms dirichlet_problem

end NonLocalLib.Application.A7.Fifth
