module

public import NonLocalLib.Application.H5PathJumpTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Borel tail integrals for the jump kernel

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1703, 1709 and 1718–1719.
DOI 10.1214/13-AOP905.
Each conditioned integral uses the kernel at the pre-jump point.
The tail threshold moves with that point. The jump law can be
infinite near zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

structure Marks (K : JumpLaw X) : Prop where
  borel : ∀ (g : Probe X), Measurable g →
    Measurable (fun z => ∫ q, g (z,q) ∂K z)
  finite : ∀ z v, 0 < v → K z (tail v) ≠ ∞

omit [ProperSpace X] [BorelSpace X] [NormedAddCommGroup X] in
theorem Marks.of_kernel (J : Kernel (X × ℝ) (X × ℝ)) [IsSFiniteKernel J]
    (hf : ∀ z v, 0 < v → J z (tail v) ≠ ∞) : Marks (⇑J) :=
  ⟨fun _ hg => (hg.stronglyMeasurable.integral_kernel_prod_right' (κ:=J)).measurable,hf⟩

def sumAt (K : JumpLaw X) (t : ℝ) (g : Probe X) (z : X × ℝ) :=
  ∫ q in tail (t-z.2), g (z,q) ∂K z

def weight (K : JumpLaw X) (t : ℝ) (z : X × ℝ) := (K z).real (tail (t-z.2))

def mean (K : JumpLaw X) (t : ℝ) (g : Probe X) (z : X × ℝ) :=
  sumAt K t g z / weight K t z

omit [ProperSpace X] [NormedAddCommGroup X] [BorelSpace X] in
theorem Marks.meas_sum (h : Marks K) (t : ℝ) (hg : Measurable g) :
    Measurable (sumAt K t g) := by
  let S := {z : (X × ℝ) × (X × ℝ) | t-z.1.2 ≤ z.2.2}
  have hs : MeasurableSet S :=
    measurableSet_le (measurable_const.sub measurable_fst.snd) measurable_snd.snd
  have he : sumAt K t g = fun z => ∫ q, S.indicator g (z,q) ∂K z := by
    funext z
    rw [sumAt,← integral_indicator (tail_measurable _)]
    rfl
  rw [he]
  exact h.borel _ (hg.indicator hs)

omit [ProperSpace X] [NormedAddCommGroup X] [BorelSpace X] in
theorem Marks.meas_weight (h : Marks K) (t : ℝ) : Measurable (weight K t) := by
  have he : weight K t = sumAt K t (fun _ => 1) := by
    funext z
    simp [weight,sumAt]
  rw [he]
  exact h.meas_sum _ measurable_const

omit [ProperSpace X] [NormedAddCommGroup X] [BorelSpace X] in
theorem Marks.meas_mean (h : Marks K) (t : ℝ) (hg : Measurable g) :
    Measurable (mean K t g) :=
  (h.meas_sum _ hg).div (h.meas_weight _)

end NonLocalLib.Application.H5Path
