module

public import NonLocalLib.Application.A7FifthKilling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Zero-exterior decay in L²

Combine (19), (4) and the full-space interaction. The estimate is
independent of existence and simplicity of a principal eigenfunction.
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

open NonLocalLib.Application.A7Domain

-- claim: A7-t2@1
/-- Theorem 2, p. 273. For the actual zero-exterior evolution, every
square-integrable initial state has an L² representative at all times
with the exact exponential bound (5), using the Rayleigh infimum (4).
The eigenfunction and uniform large-time statements are not used. -/
theorem zero_decay (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hJ : Continuous J) (h : Law J) :
    letI := finite_volume hb
    ∃ A : Mass U →L[ℝ] Mass U,
      (∀ f, ∀ᵐ x ∂volume.restrict U,
        A f x = (∫ y, J (x-y) * U.indicator (⇑f) y) - f x) ∧
      (∀ u, ∃ v, Mild A u v ∧ (∀ w, Mild A u w → EqOn w v (Ici 0))) ∧
      ∀ u : SquareData U, ∃ v : ℝ → SquareData U,
        (∀ t, 0 ≤ t → forget (volume.restrict U) (v t) =
          evolve A (forget (volume.restrict U) u) t) ∧
        ∀ t, 0 ≤ t → ‖v t‖ ≤ Real.exp (-firstValue J U * t) * ‖u‖ := by
  let _ := finite_volume hb
  obtain ⟨a,ha,_⟩ := restricted_rate hU hb hJ h.even
  obtain ⟨B,hB,he,hd⟩ := killed_square a (volume.restrict U)
  rw [first_value_eq hU hb hJ h a ha B hB] at hd
  refine ⟨killed a _,?_,fun _ => ⟨_,evolves _ _,fun _ hw => hw.unique⟩,
    fun u => ⟨evolve B u,he u,hd u⟩⟩
  intro f
  filter_upwards [ae_restrict_mem hU.measurableSet,killed_ae a f] with x hx hg
  rw [hg]
  have hi : (fun y => J (x-y) * U.indicator (⇑f) y) =
      U.indicator (fun y => a.k x y * f y) := by
    ext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy,indicator_of_mem hy,ha x hx y hy]
    simp [hy]
  rw [hi,integral_indicator hU.measurableSet]

#print axioms zero_decay

end NonLocalLib.Application.A7.Fifth
