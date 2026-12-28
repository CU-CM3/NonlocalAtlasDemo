module

public import NonLocalLib.Application.H5PathVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Vanishing fluctuations at zero lag

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Uniform boundedness and right continuity at the origin give the
zero-delay limit pointwise for each possible initial state.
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

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {U V : Path X → ℝ≥0} {b : ℝ≥0}

variable {W : ℕ → Path X → ℝ≥0}

omit [ProperSpace X] in
theorem Canonical.step_bound (hc : Canonical A L) (g : Phase X) (b : ℝ≥0) (z : X × ℝ) :
    ‖squareStep A g b z‖ ≤ (‖g‖+‖g‖)^2 := by
  have := (hc.laws z).prob
  rw [← hc.square]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ:=L z) (f:=fun p => (g (p b)-g z)^2)
    (Eventually.of_forall fun _ => square_bound g _ _)

omit [ProperSpace X] in
theorem Canonical.step_small (hc : Canonical A L) (g : Phase X) (z : X × ℝ) :
    Tendsto (fun n => squareStep A g (delta n) z) atTop (𝓝 0) := by
  have := (hc.laws z).prob
  have hm (n : ℕ) : Measurable (fun p : Path X => (g (p (delta n))-g z)^2) :=
    (((map_continuous g).measurable.comp (slot_meas _)).sub measurable_const).pow_const _
  have he : ∀ᵐ p ∂L z,
      Tendsto (fun n => (g (p (delta n))-g z)^2) atTop (𝓝 0) := by
    filter_upwards [hc.regular z,(hc.laws z).initial] with p hp h₀
    have ht := (hp.right 0).comp
      (tendsto_nhdsWithin_iff.mpr ⟨delta_zero,Eventually.of_forall delta_pos⟩)
    rw [h₀] at ht
    simpa only [Function.comp_apply,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((((map_continuous g).tendsto _).comp ht).sub_const (g z)).pow 2
  have hd := tendsto_integral_of_dominated_convergence (fun _ => (‖g‖+‖g‖)^2)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => square_bound g _ _) he
  simpa only [hc.square,integral_zero] using hd

#print axioms Canonical.step_small

end NonLocalLib.Application.H5Path
