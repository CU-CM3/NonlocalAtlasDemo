module

public import NonLocalLib.Application.H5PathStopVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Passing to the limit along increasing stopping times

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
The right-hand side uses the continuity of the Feller square
increment in the state. This is the point where a bare measurable
Markov transition would be insufficient.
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

theorem FixedTests.square_limit [IsFiniteMeasure P] (h : FixedTests F A P)
    (hc : Canonical A L) (hL : Measurable L) (hu : Usual F P)
    (ha : Adapted F) (hr : ∀ᵐ p ∂P, Regular p)
    (hs : ∀ n, Stopping F (W n)) (hw : ∀ᵐ p ∂P, Ascends W V p)
    (g : Phase X) (b : ℝ≥0) :
    (∫ p, (g (arriving W b p) - g (arriving W 0 p))^2 ∂P) =
      ∫ p, squareStep A g b (arriving W 0 p) ∂P := by
  have hm (n : ℕ) (u : ℝ≥0) := look_meas (hu.time_meas (hs n)) u
  have h₁ : Tendsto (fun n => ∫ p, (g (look (W n) b p) - g (look (W n) 0 p))^2 ∂P) atTop
      (𝓝 (∫ p, (g (arriving W b p) - g (arriving W 0 p))^2 ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (‖g‖+‖g‖)^2)
      (fun n => ((((map_continuous g).measurable.comp (hm n b)).sub
        ((map_continuous g).measurable.comp (hm n 0))).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => square_bound g _ _)
    filter_upwards [hr,hw] with p hp hx
    exact ((((map_continuous g).tendsto _).comp (hp.ascend hx b)).sub
      (((map_continuous g).tendsto _).comp (hp.ascend hx 0))).pow 2
  have h₂ : Tendsto (fun n => ∫ p, squareStep A g b (look (W n) 0 p) ∂P) atTop
      (𝓝 (∫ p, squareStep A g b (arriving W 0 p) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (‖g‖+‖g‖)^2)
      (fun n => ((step_cont A g b).measurable.comp (hm n 0)).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => hc.step_bound g _ _)
    filter_upwards [hr,hw] with p hp hx
    exact ((step_cont A g b).tendsto _).comp (hp.ascend hx 0)
  exact tendsto_nhds_unique
    (h₁.congr' (Eventually.of_forall fun n => h.square hc hL hu ha hr (hs n) g b)) h₂

#print axioms FixedTests.square_limit

end NonLocalLib.Application.H5Path
