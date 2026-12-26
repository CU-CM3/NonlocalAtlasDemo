module

public import NonLocalLib.Application.P10ContinueFiltered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spatial operators of P10, equations (3.3) and (3.4)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

def density (ρ : X → ℝ) (x y : X) := ρ (y-x)

/-- Both mass bounds are uniform up to the boundary. Lebesgue integration
uses the zero extension outside Ω. -/
theorem density_bound {ρ : X → ℝ} (Ω : Set X) (hρ : Measurable ρ)
    (hi : Integrable ρ m) (he : ∀ x, ρ (-x) = ρ x) :
    Bound (m.restrict Ω) (density ρ) ((∫ x, |ρ x| ∂m) + 1) := by
  have row (x) : Integrable (fun y => |density ρ x y|) (m.restrict Ω) ∧
      ∫ y in Ω, |density ρ x y| ∂m ≤ (∫ y, |ρ y| ∂m) + 1 := by
    have hj : Integrable (fun y => |ρ (y-x)|) m :=
      (measurePreserving_sub_right m x).integrable_comp_of_integrable hi.abs
    refine ⟨hj.integrableOn,?_⟩
    apply (setIntegral_le_integral hj (Eventually.of_forall fun _ => abs_nonneg _)).trans
    rw [integral_sub_right_eq_self (fun y => |ρ y|)]
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨hρ.comp (measurable_snd.sub measurable_fst),add_pos_of_nonneg_of_pos
    (integral_nonneg fun _ => abs_nonneg _) one_pos,row,?_⟩
  intro y
  have hs (x) : density ρ x y = density ρ y x := by
    simpa only [density,neg_sub] using he (x-y)
  simp_rw [hs]
  exact row y

structure Coeff (μ : Measure S) (Y : Type*) [MetricSpace Y] [CompactSpace Y] (C B : ℝ) where
  K : S → S → ℝ
  kernel_bound : Bound μ K C
  θ : S → C(Y,ℝ)
  measurable : StronglyMeasurable θ
  pos : 0 ≤ B
  bounded : ∀ᵐ x ∂μ, ‖θ x‖ ≤ B

namespace Coeff
variable {B : ℝ} (D : Coeff μ Y C B)
omit [AddCommGroup Y] [IsTopologicalAddGroup Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem degree (s : S) :
    ‖∫ t, D.K s t ∂μ‖ ≤ C :=
  (norm_integral_le_integral_norm _).trans (D.kernel_bound.row s).2

def mass (D : Coeff μ Y C B) : S → ℝ := fun s => ∫ t, D.K s t ∂μ

variable [IsFiniteMeasure μ]

def loss : Fibre μ ℝ ℝ C :=
  times μ D.mass D.kernel_bound.measurable.stronglyMeasurable.integral_prod_right'
    D.kernel_bound.positive.le (Eventually.of_forall D.degree)

def slowLoss : Fibre μ C(Y,ℝ) C(Y,ℝ) C where
  map x := {
    toFun := fun v => D.mass x • v
    map_add' := fun _ _ => smul_add _ _ _
    map_smul' := fun _ _ => smul_comm _ _ _ }
  pos := D.kernel_bound.positive.le
  bound := Eventually.of_forall fun x u =>
    (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right (D.degree x) (norm_nonneg u))
  meas _ hu := (D.kernel_bound.measurable.stronglyMeasurable.integral_prod_right'.smul hu).aestronglyMeasurable

def medium := times μ D.θ D.measurable D.pos D.bounded

def fastMedium (y : S → Y) (hy : StronglyMeasurable y) :=
  times μ (fun x => D.θ x (y x)) (diagonal_meas D.measurable hy) D.pos
    (D.bounded.mono fun x hx => ((D.θ x).norm_coe_le_norm _).trans hx)

def lift (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) (Y : Type*) [MetricSpace Y] [CompactSpace Y] :=
  (constant μ Y).applyLp (p := p)

def micro (hp : p ≠ ∞) (y : S → Y) (hy : StronglyMeasurable y) :=
  (D.kernel_bound.op hp - D.loss.applyLp).comp (D.fastMedium y hy).applyLp

def gain (ν : Measure Y) [IsProbabilityMeasure ν] (hp : p ≠ ∞) :=
  (lift p μ Y).comp ((D.kernel_bound.op hp).comp (avg μ ν))

def effective (ν : Measure Y) [IsProbabilityMeasure ν] (hp : p ≠ ∞) :=
  (D.gain ν hp - D.slowLoss.applyLp).comp D.medium.applyLp

end Coeff

end NonLocalLib.Application.P10.Periodic
