module

public import NonLocalLib.Application.H5PathPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · One-step transitions at arbitrary raw stopping times

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Right continuity and bounded convergence remove the countable
approximation. All comparisons use the actual coordinate process.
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

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.read_limit (hp : Regular p) (U : Path X → ℝ≥0) (b : ℝ≥0) :
    Tendsto (fun n => readAt U n b p) atTop (𝓝 (p (U p+b))) := by
  refine (hp.right (U p+b)).comp (f:=fun n => timeAt false n (U p)+b) ?_
  obtain ⟨h₁,h₂⟩ := tendsto_nhdsWithin_iff.mp (from_right (U p))
  exact tendsto_nhdsWithin_iff.mpr ⟨h₁.add_const b,
    h₂.mono fun n hn => add_lt_add_left hn b⟩

omit [ProperSpace X] in
theorem read_integral [IsFiniteMeasure P] (hU : Measurable U) (hr : ∀ᵐ p ∂P, Regular p)
    (B : Set (Path X)) (b : ℝ≥0) (f : Phase X) :
    Tendsto (fun n => ∫ p in B, f (readAt U n b p) ∂P) atTop
      (𝓝 (∫ p in B, f (p (U p+b)) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (read_integrable (P:=P.restrict B) hU n b f).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => f.toBCF.norm_coe_le_norm _)
  filter_upwards [ae_restrict_of_ae hr] with p hp
  exact (map_continuous f).continuousAt.tendsto.comp (hp.read_limit U b)

omit [ProperSpace X] in
theorem FixedTests.stopping [IsFiniteMeasure P] (h : FixedTests F A P)
    (hu : Usual F P) (hr : ∀ᵐ p ∂P, Regular p) (hs : Stopping F U)
    (hb : Sees F U B) (b : ℝ≥0) (f : Phase X) :
    (∫ p in B, f (p (U p+b)) ∂P) = ∫ p in B, A.T b f (p (U p)) ∂P := by
  have h₁ := read_integral (hu.time_meas hs) hr B b f
  have h₂ := read_integral (hu.time_meas hs) hr B 0 (A.T b f)
  have eq := tendsto_nhds_unique
    (h₁.congr' (Eventually.of_forall fun n => h.grid hu hs hb n b f)) h₂
  simpa only [add_zero] using eq

#print axioms FixedTests.stopping

end NonLocalLib.Application.H5Path
