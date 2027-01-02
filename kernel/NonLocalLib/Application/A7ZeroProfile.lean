module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7Modes
public import NonLocalLib.Application.A7FifthZeroDecay
public import NonLocalLib.Application.A7UniformPoints
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · From the variational constant to the uniform Dirichlet profile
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
  {v : ℝ → SquareData U} {w : SquareData U}

def ZeroProfile (J : X → ℝ) (U : Set X) (w : SquareData U) (v : ℝ → SquareData U) :=
  let b := firstValue J U
  let y := normalized b v
  Decay b v ∧ ∃ q, Projection J U (fun _ => 1-b) (v 0) q ∧
    Tendsto y atTop (𝓝 q) ∧ (b = 1 → y = fun _ => v 0) ∧
    (Positive (v 0) → q ≠ 0 ∧ 0 < ⟪v 0,w⟫/‖w‖^2) ∧
    (SimpleFirst J U w → q = (⟪v 0,w⟫/‖w‖^2) • w) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂volume.restrict U, |v 0 x| ≤ M) → UniformProfile U y q

theorem zero_profile (hU : IsOpen U) (hb : Bornology.IsBounded U) (hJ : Continuous J)
    (h : Law J) (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y))
    (hs : ∀ x y, k.k x y = k.k y x)
    (hB : ∀ u, ∀ᵐ x ∂volume.restrict U, B u x = (∫ y in U, k.k x y * u y) - u x)
    (hw : FirstLevel J U w) (hv : Orbit B v) : ZeroProfile J U w v := by
  let _ := finite_volume hb
  let b := firstValue J U
  let y := normalized b v
  obtain ⟨_,hb',hall,hw₀,h₀,hw',_⟩ := hw
  have ha : Acts k (fun _ => 1) B := by simpa only [Acts,spread,one_mul] using hB
  have hr : ∀ t, 0 ≤ t → ⟪v t,B (v t)⟫ ≤ -b*‖v t‖^2 := by
    unfold b
    rw [← first_value_eq hU hb hJ h k hk B hB]
    exact fun t _ => RayleighFlow.test B _ (x:=v t) trivial
  have hd : Loss (volume.restrict U) (fun _ => 1-b) :=
    ⟨aemeasurable_const,|1-b|,abs_nonneg _,Eventually.of_forall fun _ => le_rfl⟩
  obtain ⟨hc,q,hq,ht,hi⟩ := ha.profile hs hv hr hd (Eventually.of_forall fun _ => hb')
  have hp := projection_on hU hk ha hq
  have hf (he : b = 1) : y = fun _ => v 0 :=
    hv.frozen fun x => (mode_on hU hk ha b x).mpr (hall he x)
  have hy : y 0 = v 0 := by simp [y,normalized]
  refine ⟨hc,q,hp,ht,hf,fun hpos => ?_,fun hsim => ?_,fun M hM hinit => ?_⟩
  · have hg := hpos.pair h₀ hw₀
    refine ⟨?_,div_pos hg (by positivity)⟩
    intro hz
    have he := hp.2 w hw'
    rw [hz,inner_zero_left] at he
    exact hg.ne he
  · rw [hsim q hp.1,hp.2 w hw']
  have hinit' : ∀ᵐ x ∂volume.restrict U, |y 0 x| ≤ M := by rwa [hy]
  rcases hb'.eq_or_lt with he|he
  · have hq' : q = v 0 := tendsto_nhds_unique ht (by rw [show normalized b v = _ from hf he]; exact tendsto_const_nhds)
    change UniformProfile U y q
    rw [hf he,hq']
    apply uniform_points hU _ ⟨M,hM,fun _ _ => hinit⟩ (fun hh => ⟨fun _ => hh,hh⟩)
    exact fun _ he' => Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simpa using he'.le
  obtain ⟨ht',hm⟩ := (hi M hM hinit').2.2.2 (1-b) (sub_pos.mpr he) (Eventually.of_forall fun _ => le_rfl)
  apply uniform_points hU ht' hm
  intro hg
  rw [show normalized b v 0 = v 0 from hy] at hg
  exact ⟨regular_orbit hU hb hJ hk ha hv hg b,regular_mode hU hb hJ hp.1 he⟩

end NonLocalLib.Application.A7.Fifth
