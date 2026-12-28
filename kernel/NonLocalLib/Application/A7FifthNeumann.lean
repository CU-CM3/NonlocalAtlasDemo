module

public import NonLocalLib.Application.A7FifthRayleigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The L² estimate on the physical domain

Identify the pair integral with the one over Ω and apply the
variational bound to the unique mass-space solution.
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

abbrev SquareData (U : Set X) := Lp ℝ 2 (volume.restrict U)

theorem same_gap (hU : IsOpen U) (a : Jump.Rate X)
    (ha : ∀ x ∈ U, ∀ y ∈ U, a.k x y = J (x-y)) :
    beta (volume.restrict U) a.k = beta (volume.restrict U) (fun x y => J (x-y)) := by
  have hp : ∀ u : SquareData U, Interaction.Scalar.dirichlet (volume.restrict U)
      a.k (⇑u) (⇑u) = Interaction.Scalar.dirichlet (volume.restrict U)
        (fun x y => J (x-y)) (⇑u) (⇑u) := by
    intro u
    unfold Interaction.Scalar.dirichlet
    congr 1
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hU.measurableSet),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU.measurableSet)] with z hx hy
    simp only [Interaction.Scalar.density,ha _ hx _ hy]
  unfold beta
  simp only [hp]

-- claim: A7-t4-2@1
/-- Theorem 4.2, (29) on p. 289. The L² representative of the L¹
integral solution of (8) satisfies the exponential estimate with the
infimum of the quotient (27) itself. No strict gap or uniform decay
is concluded. The estimate holds with zero gap as well. -/
theorem neumann_square (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hn : U.Nonempty) (hJ : Continuous J) (he : ∀ z, J (-z) = J z) (u : SquareData U) :
    letI := finite_volume hb
    ∃ A : Mass U →L[ℝ] Mass U, (∀ f, ∀ᵐ x ∂volume.restrict U,
        A f x = ∫ y in U, J (x-y) * (f y - f x)) ∧
      ∀ w, Mild A (forget (volume.restrict U) u) w →
        ∃ v : ℝ → SquareData U, (∀ t, 0 ≤ t → ⇑(v t) =ᵐ[volume.restrict U] ⇑(w t)) ∧
          ∀ t, 0 ≤ t → ‖v t - center u‖ ≤ Real.exp
            (-beta (volume.restrict U) (fun x y => J (x-y)) * t) * ‖u - center u‖ := by
  let _ := finite_volume hb
  have hp : (volume.restrict U).real univ ≠ 0 := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact (ENNReal.toReal_pos (hU.measure_pos volume hn).ne'
      (isFiniteMeasure_restrict.mp (finite_volume hb))).ne'
  obtain ⟨a,ha,hs⟩ := restricted_rate hU hb hJ he
  refine ⟨Jump.generator a a _,?_,fun w hw => ?_⟩
  · intro f
    filter_upwards [ae_restrict_mem hU.measurableSet,Jump.act_ae a a f] with x hx heq
    change Jump.act a a f x = _
    rw [heq,Interaction.net]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    rw [Jump.transfer,ha x hx y hy,mul_sub]
  obtain ⟨v,hv,hd⟩ := square_decay a hs hp u
  rw [same_gap hU a ha] at hd
  refine ⟨v,fun t ht => ?_,hd⟩
  rw [hw.unique (show t ∈ Ici 0 from ht),← hv t ht]
  exact (forget_ae _).symm

#print axioms neumann_square

end NonLocalLib.Application.A7.Fifth
