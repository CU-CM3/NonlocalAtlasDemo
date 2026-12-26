module

public import NonLocalLib.Application.P10ContinueOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realization of the periodic variable on Lᵖ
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

def sample (μ : Measure S) (y : S → Y) (hy : StronglyMeasurable y) :
    Fibre μ C(Y,ℝ) ℝ 1 where
  map x := {
    toFun := fun u => u (y x)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  pos := zero_le_one
  bound := Eventually.of_forall fun x u => by
    rw [one_mul]
    exact u.norm_coe_le_norm (y x)
  meas _ hu := (diagonal_meas hu hy).aestronglyMeasurable

def constant (μ : Measure S) (Y : Type*) [MetricSpace Y] [CompactSpace Y] :
    Fibre μ ℝ C(Y,ℝ) 1 where
  map _ := {
    toFun := ContinuousMap.const Y
    map_add' := by intros; ext; rfl
    map_smul' := by intros;ext; rfl }
  pos := zero_le_one
  bound := Eventually.of_forall fun x u => by
    rw [one_mul]
    exact ContinuousMap.norm_le _ (norm_nonneg _)|>.mpr fun _ => le_rfl
  meas _ hu := by
    have hc : Continuous (ContinuousMap.const Y : ℝ → C(Y,ℝ)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
    exact (hc.comp_stronglyMeasurable hu).aestronglyMeasurable

omit [AddCommGroup Y] [IsTopologicalAddGroup Y] [SecondCountableTopology Y]
    [ν.IsAddLeftInvariant] in
theorem cell_integrable (ν : Measure Y) [IsProbabilityMeasure ν] (u : C(Y,ℝ)) :
    Integrable (⇑u) ν :=
  (integrable_const ‖u‖).mono' u.continuous.aestronglyMeasurable
    (Eventually.of_forall fun _ => u.norm_coe_le_norm _)

omit [AddCommGroup Y] [IsTopologicalAddGroup Y] [SecondCountableTopology Y]
    [ν.IsAddLeftInvariant] in
theorem cell_bound (ν : Measure Y) [IsProbabilityMeasure ν] (u : C(Y,ℝ)) :
    ‖∫ y, u y ∂ν‖ ≤ ‖u‖ := by
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (cell_integrable ν u).norm (integrable_const ‖u‖)
    (fun _ => u.norm_coe_le_norm _)).trans_eq (by simp)

def averageMap (μ : Measure S) (ν : Measure Y) [IsProbabilityMeasure ν] :
    Fibre μ C(Y,ℝ) ℝ 1 where
  map _ := {
    toFun := fun u => ∫ y, u y ∂ν
    map_add' := by
      intro u v
      exact integral_add (cell_integrable ν u) (cell_integrable ν v)
    map_smul' := by
      intro c u
      exact integral_smul c (⇑u) }
  pos := zero_le_one
  bound := Eventually.of_forall fun _ u => by
    rw [one_mul]
    exact cell_bound ν u
  meas _ hu := by
    have h := diagonal_meas (hu.comp_measurable (measurable_fst (β := Y)))
      (measurable_snd.stronglyMeasurable)
    exact h.integral_prod_right'.aestronglyMeasurable

def times {Z : Type*} [NormedRing Z] [NormedAlgebra ℝ Z]
    (μ : Measure S) (θ : S → Z) (hθ : StronglyMeasurable θ)
    (hc : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖θ x‖ ≤ C) : Fibre μ Z Z C where
  map x := {
    toFun := fun v => θ x * v
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun _ _ => mul_smul_comm _ _ _ }
  pos := hc
  bound := hb.mono fun x hx u => (norm_mul_le (θ x) u).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg u))
  meas _ hu := (hθ.mul hu).aestronglyMeasurable

def reconstruct (μ : Measure X) (P : Cell X Y) (e : ℝ) : Lp C(Y,ℝ) p μ →L[ℝ] Lp ℝ p μ :=
  (sample μ (P.phase e) (P.phase_cont e).stronglyMeasurable).applyLp

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ X] [IsTopologicalAddGroup Y] in
theorem reconstruct_coe (μ : Measure X) (P : Cell X Y) (e : ℝ) (u : Lp C(Y,ℝ) p μ) :
    ⇑(reconstruct μ P e u) =ᵐ[μ] fun x => u x (P.phase e x) :=
  (sample μ (P.phase e) (P.phase_cont e).stronglyMeasurable).coe u

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ X] [IsTopologicalAddGroup Y] in
theorem reconstruct_norm (μ : Measure X) (P : Cell X Y) (e : ℝ) :
    ‖reconstruct (p := p) μ P e‖ ≤ 1 :=
  (sample μ (P.phase e) (P.phase_cont e).stronglyMeasurable).boundLp p

end NonLocalLib.Application.P10.Periodic
