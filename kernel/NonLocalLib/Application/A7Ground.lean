module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7Modes
public import NonLocalLib.Application.A7FifthZeroDecay
public import NonLocalLib.Application.A7Superharmonic
public import NonLocalLib.Kernel.ProfilePrincipal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Attainment and strict positivity of the first Dirichlet level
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

variable {R : ℝ}

variable {k : Jump.Rate X} {B : SquareData U →L[ℝ] SquareData U}

theorem gain_ae (hU : IsOpen U)
    (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y)) (hB : Gain k B) (v : SquareData U) :
    ∀ᵐ x ∂volume.restrict U, B v x = gain J U v x := by
  have hi := ae_restrict_mem (μ:=volume) hU.measurableSet
  filter_upwards [hi,hB v] with x hx he
  rw [he]
  apply integral_congr_ae
  filter_upwards [hi] with y hy
  rw [hk x hx y hy]

theorem mode_of_gain (hU : IsOpen U) (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y))
    (hB : Gain k B) (v : SquareData U) (r : ℝ) :
    B v = r • v ↔ Mode J U (fun _ => r) v := by
  have hh := gain_ae hU hk hB v
  constructor
  · intro h
    rw [h] at hh
    filter_upwards [hh,Lp.coeFn_smul r v] with x hx hy
    rwa [hy,Pi.smul_apply,smul_eq_mul] at hx
  intro h
  apply Lp.ext
  filter_upwards [hh,h,Lp.coeFn_smul r v] with x hx hz hy
  rw [hx,hy,Pi.smul_apply,smul_eq_mul,hz]

variable [Nontrivial X]

theorem cap_witness (hU : IsOpen U) (hb : Bornology.IsBounded U) (hne : U.Nonempty)
    (h : Law J) (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y)) (hB : Gain k B) :
    ∃ v : SquareData U, v ≠ 0 ∧ Positive v ∧ Positive (v-B v) := by
  let _ := finite_volume hb
  obtain ⟨R,hR⟩ := hb.isCompact_closure.exists_bound_of_continuousOn continuous_id.continuousOn
  have hr (x) (hx : x ∈ U) : ‖x‖ ≤ R := hR _ (subset_closure hx)
  have hi := ae_restrict_mem (μ:=volume) hU.measurableSet
  have hm : MemLp (barrier U R) 2 (volume.restrict U) :=
    MemLp.of_bound (barrier_measurable hU R).aestronglyMeasurable _
      (Eventually.of_forall (barrier_abs hr))
  let v := hm.toLp _
  have hv : ∀ᵐ x ∂volume.restrict U, v x = cap R x := by
    filter_upwards [hm.coeFn_toLp,hi] with x hx hy
    exact hx.trans (indicator_of_mem hy _)
  have hp : Positive v := by
    filter_upwards [hv,hi] with x hx hy
    rw [hx]
    linarith [cap_pos (hr x hy),sq_nonneg R]
  refine ⟨v,?_,hp,?_⟩
  · intro hz
    have h₀ : NeZero (volume.restrict U) :=
      ⟨by
        intro he
        have hi' := Measure.restrict_apply_univ (μ:=volume) (s:=U)
        rw [he,FunLike.coe_zero,Pi.zero_apply] at hi'
        exact (hU.measure_pos volume hne).ne hi'⟩
    rw [hz] at hp
    obtain ⟨x,hx,hy⟩ := (hp.and (Lp.coeFn_zero ℝ 2 (volume.restrict U))).exists
    exact hx.ne' hy
  filter_upwards [hi,Lp.coeFn_sub v (B v),hv,gain_ae hU hk hB v] with x hx hy hz ht
  rw [hy,Pi.sub_apply,hz,ht,gain,integral_congr_ae (hv.mono fun y h' =>
    congrArg (J (x-y) * ·) h')]
  exact sub_pos.mpr (strict_cap hU hr h hx)

end NonLocalLib.Application.A7.Fifth
