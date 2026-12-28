module

public import NonLocalLib.Application.H5PathVarianceLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · No discrepancy at a predictable limit

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
The delay tends to zero. Right continuity selects the terminal state,
while the second moment function tends to zero. The discrepancy for
each bounded Feller test therefore vanishes almost surely.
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

theorem FixedTests.no_discrepancy [IsFiniteMeasure P] (h : FixedTests F A P)
    (hc : Canonical A L) (hL : Measurable L) (hu : Usual F P)
    (ha : Adapted F) (hr : ∀ᵐ p ∂P, Regular p)
    (hs : ∀ n, Stopping F (W n)) (hv : Stopping F V)
    (hw : ∀ᵐ p ∂P, Ascends W V p) (g : Phase X) :
    ∀ᵐ p ∂P, g (arriving W 0 p) = g (look V 0 p) := by
  have hm (u : ℝ≥0) := arriving_meas (fun n => hu.time_meas (hs n)) u
  let Y := fun p => (g (look V 0 p) - g (arriving W 0 p))^2
  have hi : Integrable Y P :=
    (integrable_const ((‖g‖+‖g‖)^2)).mono'
      ((((map_continuous g).measurable.comp (look_meas (hu.time_meas hv) 0)).sub
        ((map_continuous g).measurable.comp (hm 0))).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => square_bound g _ _)
  have h₁ : Tendsto (fun n => ∫ p, (g (arriving W (delta n) p) - g (arriving W 0 p))^2 ∂P)
      atTop (𝓝 (∫ p, Y p ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (‖g‖+‖g‖)^2)
      (fun n => ((((map_continuous g).measurable.comp (hm (delta n))).sub
        ((map_continuous g).measurable.comp (hm 0))).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => square_bound g _ _)
    filter_upwards [hr,hw] with p hp hx
    simp only [Y,look,add_zero,hp.after]
    exact ((((map_continuous g).tendsto _).comp (hp.with_delay hx)).sub_const _).pow 2
  have h₂ : Tendsto (fun n => ∫ p, squareStep A g (delta n) (arriving W 0 p) ∂P) atTop
      (𝓝 (∫ _ : Path X, (0:ℝ) ∂P)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => (‖g‖+‖g‖)^2)
      (fun n => ((step_cont A g (delta n)).measurable.comp (hm 0)).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => hc.step_bound g _ _)
      (Eventually.of_forall fun _ => hc.step_small g _)
  rw [integral_zero] at h₂
  have hz := tendsto_nhds_unique
    (h₁.congr' (Eventually.of_forall fun n =>
      h.square_limit hc hL hu ha hr hs hw g (delta n))) h₂
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz
  filter_upwards [he] with p hp
  have h₀ : (g (look V 0 p) - g (arriving W 0 p))^2 = 0 := hp
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h₀)).symm

#print axioms FixedTests.no_discrepancy

end NonLocalLib.Application.H5Path
