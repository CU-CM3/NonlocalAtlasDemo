module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7Modes
public import NonLocalLib.Application.A7FifthZeroDecay
public import NonLocalLib.Application.A7Regular
public import NonLocalLib.Kernel.ProfileFree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Recovering uniform convergence from an essential bound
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
    {v : ℝ → SquareData U} {q : SquareData U}

theorem regular_orbit (hU : IsOpen U) (hb : Bornology.IsBounded U) (hJ : Continuous J)
    (hk : ∀ x ∈ U, ∀ y ∈ U, k.k x y = J (x-y)) (hB : Acts k (fun _ => 1) B)
    (hv : Orbit B v) (hu : Regular U (v 0)) (b t : ℝ) :
    Regular U (normalized b v t) := by
  have hR (w : SquareData U) : Regular U (shift B 1 w) :=
    ⟨_,(gain_continuous hU hb hJ w).mono subset_closure,gain_ae hU hk hB.gain _⟩
  have he : Regular U (normalized 1 v t) := by rw [hv.free]; exact hu.add (hR _)
  have hi := he.scale ((exp (1*t))⁻¹)
  rw [normalized,inv_smul_smul₀ (exp_pos _).ne'] at hi
  exact hi.scale _

theorem regular_mode (hU : IsOpen U) (hb : Bornology.IsBounded U) (hJ : Continuous J)
    (hq : FirstMode J U q) (hr : firstValue J U < 1) : Regular U q := by
  refine ⟨fun x => gain J U q x / (1-firstValue J U),
    ((gain_continuous hU hb hJ q).mono subset_closure).div_const _,?_⟩
  filter_upwards [hq] with x hx
  exact (eq_div_iff (sub_pos.mpr hr).ne').mpr ((mul_comm _ _).trans hx)

def UniformProfile (U : Set X) (v : ℝ → SquareData U) (q : SquareData U) :=
  UniformLimit v q ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ᵐ x ∂volume.restrict U, |v t x| ≤ C) ∧
    (Regular U (v 0) → ∃ (f : ℝ → X → ℝ) (g : X → ℝ), (∀ t, Represents U (v t) (f t)) ∧
      Represents U q g ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ x ∈ U, |f t x| ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x ∈ U, |f t x-g x| ≤ ε)

theorem uniform_points (hU : IsOpen U) (ht : UniformLimit v q)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ᵐ x ∂volume.restrict U, |v t x| ≤ C)
    (hr : Regular U (v 0) → (∀ t, Regular U (v t)) ∧ Regular U q) :
    UniformProfile U v q := by
  refine ⟨ht,hc,fun hv => ?_⟩
  obtain ⟨hr,⟨g,hg,he⟩⟩ := hr hv
  obtain ⟨C,hC,hb⟩ := hc
  choose f hf using hr
  refine ⟨f,g,hf,⟨hg,he⟩,⟨C,hC,fun t hs => ?_⟩,fun ε hε => ?_⟩
  · apply everywhere_le hU (hf t).1.abs
    filter_upwards [hb t hs,(hf t).2] with x hx hy
    rwa [← hy]
  filter_upwards [ht ε hε] with t hs
  apply everywhere_le hU ((hf t).1.sub hg).abs
  filter_upwards [hs,(hf t).2,he] with x hx hy hz
  rwa [Pi.sub_apply,← hy,← hz]

end NonLocalLib.Application.A7.Fifth
