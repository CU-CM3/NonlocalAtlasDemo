module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7Modes
public import NonLocalLib.Application.A7FifthZeroDecay
public import NonLocalLib.Application.A7Ground
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The first level, including the case of vanishing internal gain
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

def FirstMode (J : X → ℝ) (U : Set X) := Mode J U (fun _ => 1-firstValue J U)

def SimpleFirst (J : X → ℝ) (U : Set X) (w : SquareData U) :=
  ∀ x, FirstMode J U x → x = (⟪x,w⟫/‖w‖^2) • w

def PositiveRows (J : X → ℝ) (U : Set X) :=
  ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂volume.restrict U, 0 < J (x-y)

def FirstLevel (J : X → ℝ) (U : Set X) (w : SquareData U) :=
  0 < firstValue J U ∧ firstValue J U ≤ 1 ∧
    (firstValue J U = 1 → ∀ x, FirstMode J U x) ∧
    w ≠ 0 ∧ 0 ≤ w ∧ FirstMode J U w ∧
    (PositiveRows J U → firstValue J U < 1 ∧ Positive w ∧ SimpleFirst J U w)

variable [Nontrivial X] {k : Jump.Rate X} {B : SquareData U →L[ℝ] SquareData U}

theorem first_level (hU : IsOpen U) (hb : Bornology.IsBounded U) (hne : U.Nonempty)
    (hJ : Continuous J) (h : Law J)
    (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y)) (hs : ∀ x y, k.k x y = k.k y x)
    (hB : ∀ u, ∀ᵐ x ∂volume.restrict U, B u x = (∫ y in U, k.k x y * u y) - u x) :
    ∃ w, FirstLevel J U w := by
  let _ := finite_volume hb
  have ha : Acts k (fun _ => 1) B := by simpa only [Acts,spread,one_mul] using hB
  obtain ⟨v,hv,hp,hv'⟩ := cap_witness hU hb hne h hk ha.gain
  have hi := ae_restrict_mem (μ:=volume) hU.measurableSet
  have hh : ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂volume.restrict U, k.k x y = J (x-y) :=
    hi.mono fun x hx => hi.mono fun y hy => hk x hx y hy
  have hg := ha.principal hs (hh.mono fun x hx => hx.mono fun y hy =>
    (h.nonneg _).trans_eq hy.symm) hp.nonneg hv
  rw [first_value_eq hU hb hJ h k hk B hB] at hg
  have hl := hg.below_one (shifted_symm (ha.symm hs) 1) hp hv'
  obtain ⟨hr,hz,w,hw,hn,he,hpos⟩ := hg
  have hmode (x) : shift B 1 x = (1-firstValue J U) • x ↔ FirstMode J U x :=
    mode_of_gain hU hk ha.gain x _
  refine ⟨w,by linarith,by linarith,?_,hw,hn,(hmode _).mp he,fun h' => ?_⟩
  · intro h₁ x
    apply (hmode x).mp
    have hu := sub_eq_zero.mpr h₁.symm
    rw [hz hu,hu,zero_smul]
  have hpo : Improves (shift B 1) := by
    apply ha.gain.improves
    filter_upwards [hh,h'] with x hx hy
    filter_upwards [hx,hy] with y ha' hb'
    rwa [ha']
  obtain ⟨h₁,h₂,h₃⟩ := hpos hpo
  exact ⟨sub_pos.mp h₁,h₂,fun x hx => h₃ x ((hmode x).mpr hx)⟩

end NonLocalLib.Application.A7.Fifth
