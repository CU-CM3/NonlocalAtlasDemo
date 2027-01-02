module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7Modes
public import NonLocalLib.Application.A7FifthZeroDecay
public import NonLocalLib.Application.A7ZeroProfile
public import NonLocalLib.Application.A7NeumannLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Full zero-exterior evolution and selection of the principal mode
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

open Jump.Square ProfileFlow NonLocalLib.Application.A7Domain
variable {U : Set X} {d : X → ℝ} {b : ℝ}

variable {R : ℝ}

variable [Nontrivial X]

def Exterior (J : X → ℝ) (U : Set X) (A : Mass U →L[ℝ] Mass U) :=
  ∀ f, ∀ᵐ x ∂volume.restrict U, A f x = (∫ y, J (x-y)*U.indicator (⇑f) y) - f x

-- claim: A7-t2@2
/-- Theorem 2 with the projected profile. A simple first level yields
the fixed eigenfunction formula. Without simplicity the whole first
space contributes, also when the gain operator is zero. -/
theorem exterior_law (hU : IsOpen U) (hb : Bornology.IsBounded U) (hne : U.Nonempty)
    (hJ : Continuous J) (h : Law J) :
    letI := finite_volume hb
    ∃ (A : Mass U →L[ℝ] Mass U) (w : SquareData U),
      Exterior J U A ∧ FirstLevel J U w ∧
      (∀ u, ∃ v, Mild A u v ∧ (∀ z, Mild A u z → EqOn z v (Ici 0))) ∧
      ∀ u : SquareData U, ∃ v, v 0 = u ∧ Lifted U u A v ∧ ZeroProfile J U w v := by
  let _ := finite_volume hb
  obtain ⟨k,hk,hs⟩ := restricted_rate hU hb hJ h.even
  obtain ⟨B,hB,he,_⟩ := killed_square k (volume.restrict U)
  obtain ⟨w,hw⟩ := first_level hU hb hne hJ h hk hs hB
  refine ⟨killed k _,w,?_,hw,fun _ => ⟨_,evolves _ _,fun _ hz => hz.unique⟩,fun u => ?_⟩
  · intro f
    filter_upwards [ae_restrict_mem hU.measurableSet,killed_ae k f] with x hx hg
    rw [hg]
    have hi : (fun y => J (x-y) * U.indicator (⇑f) y) =
        U.indicator (fun y => k.k x y * f y) := by
      ext y
      by_cases hy : y ∈ U
      · rw [indicator_of_mem hy,indicator_of_mem hy,hk x hx y hy]
      simp [hy]
    rw [hi,integral_indicator hU.measurableSet]
  refine ⟨evolve B u,initial B u,fun z hz t ht => ?_,
    zero_profile hU hb hJ h hk hs hB hw (Semigroup.derivative B u)⟩
  rw [hz.unique ht,← he u t ht]
  exact (forget_ae _).symm

#print axioms exterior_law

end NonLocalLib.Application.A7.Fifth
