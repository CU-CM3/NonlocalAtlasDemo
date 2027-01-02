module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7Modes
public import NonLocalLib.Application.A7RateFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Projection and endpoint law for the centered solution of (8)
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

def CenteredLaw (J : X → ℝ) (U : Set X) [IsFiniteMeasure (volume.restrict U)]
    (u : SquareData U) (v : ℝ → SquareData U) :=
  v 0 = u ∧ (∀ t, 0 ≤ t → ‖v t-center u‖ ≤ exp (-gap J U*t)*‖u-center u‖) ∧
    ∃ q, Projection J U (excess J U) (u-center u) q ∧
      Asymptotics (excess J U) (normalized (gap J U) (fun t => v t-center u)) q

theorem restricted_profile (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hJ : Continuous J) (hn : ∀ x, 0 ≤ J x) (he : ∀ z, J (-z) = J z)
    {k : Jump.Rate X} (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y))
    (hs : ∀ x y, k.k x y = k.k y x) (u : SquareData U) :
    letI := finite_volume hb
    let μ := volume.restrict U
    ∃ v, (∀ t, 0 ≤ t → forget μ (v t) = evolve (Jump.generator k k μ) (forget μ u) t) ∧
      CenteredLaw J U u v := by
  let _ := finite_volume hb
  intro μ
  have hm : μ.real univ ≠ 0 := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact (ENNReal.toReal_pos (hU.measure_pos volume hne).ne'
      (isFiniteMeasure_restrict.mp (finite_volume hb))).ne'
  obtain ⟨B,hB,hv⟩ := square_action k k μ
  let w := fun s => evolve B u s - center u
  have hw : Orbit B w := by
    intro s
    unfold w
    rw [map_sub,constant_equilibrium k B hB u,sub_zero]
    exact (Semigroup.derivative B u s).sub_const _
  have hE : ∀ t, 0 ≤ t → ⟪w t,B (w t)⟫ ≤ -gap J U * ‖w t‖^2 := by
    intro t ht
    rw [gap,← same_gap hU k hk,← beta_eq k hs B hB]
    exact RayleighFlow.test B zeroAverage (centered hm u _ (total k hs u _ ht (hv u t ht)))
  have hf : ∀ᵐ x ∂μ, gap J U ≤ degree J U x :=
    (ae_restrict_mem hU.measurableSet).mono (fun x hx => Sixth.rate_floor hU hb hJ hn he x hx)
  have ha := jump_acts k (degree_ae hU hk) hB
  obtain ⟨ht,q,hq,hi⟩ := ha.profile hs hw hE (degree_loss k _ (degree_ae hU hk)) hf
  have hz : w 0 = u-center u := by simp [w]
  rw [hz] at hq
  refine ⟨evolve B u,hv u,initial B u,fun t he => ?_,q,projection_on hU hk ha hq,hi⟩
  exact (ht t he).trans_eq (by rw [hz])

end NonLocalLib.Application.A7.Fifth
