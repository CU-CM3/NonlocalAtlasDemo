module

public import NonLocalLib.Application.P10StateShort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The true cell operator for short-range bonds
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X}
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {Ω : Set X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]
  {S : Scales Ω Y}

variable (b : Bond m) (c : C(Y × Y,ℝ)) (S : Scales Ω Y)


def integrand (y : Y) (v : X → ℝ) (z : X) :=
  b.g z * (c (y,y+S.P.proj z) * v z)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompactSpace Y] in
theorem integrand_meas (y : Y) {v : X → ℝ} (h : Measurable v) :
    Measurable (integrand b c S y v) := by
  have hc := c.continuous.comp ((continuous_const (y := y)).prodMk
    ((continuous_const (y := y)).add S.P.cont))
  exact b.meas.mul (hc.measurable.mul h)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [IsTopologicalAddGroup Y] in
theorem integrand_le (y : Y) (v : X → ℝ) (z : X) {a : ℝ} (hv : ‖v z‖ ≤ a) :
    ‖integrand b c S y v z‖ ≤ |b.g z| * (‖c‖ * a) := by
  unfold integrand
  rw [norm_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (c.norm_coe_le_norm _) hv
    (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] in
theorem integrand_int (y : Y) {v : X → ℝ} (h : Measurable v) {a : ℝ}
    (hv : ∀ z, ‖v z‖ ≤ a) : Integrable (integrand b c S y v) m :=
  (b.finite.abs.mul_const (‖c‖ * a)).mono' (integrand_meas b c S y h).aestronglyMeasurable
    (Eventually.of_forall fun z => integrand_le b c S y v z (hv z))

def shiftTest (y : Y) (u : C(Y,ℝ)) (z : X) := u (y + S.P.proj z)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] in
theorem shift_meas (y : Y) (u : C(Y,ℝ)) : Measurable (shiftTest S y u) :=
  (u.continuous.comp ((continuous_const (y := y)).add S.P.cont)).measurable

def cellValue (u : C(Y,ℝ)) : C(Y,ℝ) where
  toFun y := ∫ z, integrand b c S y (shiftTest S y u) z ∂m
  continuous_toFun := by
    refine continuous_of_dominated (F := fun y => integrand b c S y (shiftTest S y u))
      (fun y => (integrand_meas b c S y (shift_meas S y u)).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun z => integrand_le b c S y _ z
        (u.norm_coe_le_norm _)) (b.finite.abs.mul_const (‖c‖ * ‖u‖)) ?_
    filter_upwards with z
    exact continuous_const.mul ((c.continuous.comp (continuous_id.prodMk
      (continuous_id.add continuous_const))).mul
      (u.continuous.comp (continuous_id.add continuous_const)))

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] in
theorem cell_le (u : C(Y,ℝ)) : ‖cellValue b c S u‖ ≤ b.size * ‖c‖ * ‖u‖ := by
  have hb := b.nonneg
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (integrand_int b c S y (shift_meas S y u)
    (fun _ => u.norm_coe_le_norm _)).norm (b.finite.abs.mul_const (‖c‖ * ‖u‖))
    (fun z => integrand_le b c S y _ z (u.norm_coe_le_norm _))).trans
  rw [integral_mul_const,← mul_assoc]
  exact le_rfl

def cellOp : C(Y,ℝ) →L[ℝ] C(Y,ℝ) := by
  have hi (y : Y) (u : C(Y,ℝ)) := integrand_int b c S y (shift_meas S y u)
    (fun _ => u.norm_coe_le_norm _)
  let L : C(Y,ℝ) →ₗ[ℝ] C(Y,ℝ) := {
    toFun := cellValue b c S
    map_add' := by
      intro u v
      ext y
      simp only [cellValue,ContinuousMap.coe_mk,add_apply]
      rw [← integral_add (hi y u) (hi y v)]
      simp [integrand,shiftTest,mul_add]
    map_smul' := by
      intro a u
      ext y
      simp only [cellValue,ContinuousMap.coe_mk,smul_apply,RingHom.id_apply]
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with z
      simp [integrand,shiftTest,smul_eq_mul]
      ring
  }
  exact L.mkContinuous (b.size * ‖c‖) (cell_le b c S)

def shortFibre (μ₁ : Measure X) : Fibre μ₁ C(Y,ℝ) C(Y,ℝ) (b.size * ‖c‖) where
  map _ := (cellOp b c S).toLinearMap
  pos := mul_nonneg b.nonneg (norm_nonneg _)
  bound := Eventually.of_forall fun _ u => cell_le b c S u
  meas _ h := ((cellOp b c S).continuous.comp_stronglyMeasurable h).aestronglyMeasurable

end NonLocalLib.Application.P10.Periodic.State
