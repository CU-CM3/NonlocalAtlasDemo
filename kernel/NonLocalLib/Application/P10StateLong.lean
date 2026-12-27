module

public import NonLocalLib.Application.P10StateMultiplier
public import NonLocalLib.Application.P10TimeConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long-range bonds, their transposes and their diagonal losses
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {Ω : Set X} [IsFiniteMeasure (m.restrict Ω)] {ε : ℕ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => m.restrict Ω

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]



variable (S : Scales Ω Y) (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {k : X → X → ℝ} {c : ℝ}

def longAction (h : Bound (m.restrict Ω) k c) (hp : p ≠ ∞) : Consistent (S.bridge m ν hp) where
  micro _ := h.op hp
  regular := (Coeff.lift p μ Y).comp ((h.op hp).comp (avg μ ν))
  uniform := ⟨c,fun _ => h.op_norm hp⟩
  strong u := by
    change Tendsto (fun n => h.op hp (reconstruct μ S.P (S.e n) u) -
      reconstruct μ S.P (S.e n) (Coeff.lift p μ Y (h.op hp (avg μ ν u)))) atTop (𝓝 0)
    simp_rw [Coeff.lift_id S.P]
    exact tendsto_sub_nhds_zero_iff.mpr
      (filtered_limit ν S.openSet.measurableSet S.P h hp
        (fun n => (S.positive n).ne') S.vanish u)

def longEntry (h : Bound (m.restrict Ω) k c) (hp : p ≠ ∞) (hq : q ≠ ∞) : Entry (S.pairing m ν hp hq) where
  direct := longAction S ν h hp
  dual := longAction S ν (TimeFilter.transpose h) hq
  adjoint _ := TimeFilter.transpose_pair h hp hq

def rowValue (k : X → X → ℝ) (m₁ : Measure X) (f : X → ℝ) (x : X) :=
  ∫ t, k x t * f t ∂m₁

omit [m.IsAddHaarMeasure] [FiniteDimensional ℝ X] [BorelSpace X] [IsFiniteMeasure (m.restrict Ω)]
    [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem row_bound' (h : Bound (m.restrict Ω) k c) {b : ℝ} {f : X → ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ b) (x : X) :
    ‖rowValue k μ f x‖ ≤ c * b := by
  have hm : Measurable (k x) := h.measurable.comp (measurable_const.prodMk measurable_id)
  have hi := (h.row x).1.mul_const b
  have hu (t) : ‖k x t * f t‖ ≤ |k x t| * b := (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hb t) (abs_nonneg _))
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (hi.mono' (hm.mul hf).aestronglyMeasurable
    (Eventually.of_forall hu)).norm hi hu).trans
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h.row x).2 ((norm_nonneg _).trans (hb x))

/-- This is the integral of the actual oscillatory material coefficient
against the bond, including the boundary truncation. -/
def longLoss (h : Bound (m.restrict Ω) k c) (g : C(Y,ℝ)) : Multiplier m S where
  a n := rowValue k μ (fun t => g (S.P.phase (S.e n) t))
  b x := ContinuousMap.const Y (rowValue k μ (fun _ => ∫ y, g y ∂ν) x)
  am n := (h.measurable.stronglyMeasurable.mul
    (((g.continuous.comp (S.P.phase_cont _)).stronglyMeasurable).comp_measurable
      measurable_snd)).integral_prod_right'
  bm := by
    have hm : Continuous (ContinuousMap.const Y : ℝ → C(Y,ℝ)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
    exact hm.comp_stronglyMeasurable
      (h.measurable.stronglyMeasurable.mul
        (stronglyMeasurable_const (b := ∫ y, g y ∂ν))).integral_prod_right'
  cap := c * ‖g‖
  pos := mul_nonneg h.positive.le (norm_nonneg _)
  bound n := Eventually.of_forall (row_bound' h
    (g.continuous.comp (S.P.phase_cont (S.e n))).measurable (fun _ => g.norm_coe_le_norm _))
  regular := Eventually.of_forall fun x =>
    (ContinuousMap.norm_le _ (mul_nonneg h.positive.le (norm_nonneg _))).mpr
      fun _ => row_bound' h measurable_const (fun _ => cell_bound ν g) x
  error := by
    filter_upwards with x
    have hm : Measurable (k x) := h.measurable.comp (measurable_const.prodMk measurable_id)
    exact tendsto_sub_nhds_zero_iff.mpr (integrate_row ν S.openSet.measurableSet S.P hm
      (stronglyMeasurable_const (b := g)) ((h.row x).1.mul_const ‖g‖)
      (fun n => (S.positive n).ne') S.vanish)

end NonLocalLib.Application.P10.Periodic.State
