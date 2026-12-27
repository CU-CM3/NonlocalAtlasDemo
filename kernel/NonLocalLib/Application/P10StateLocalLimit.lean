module

public import NonLocalLib.Application.P10StateCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-bond consistency up to the boundary for continuous data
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
    {Ω : Set X} {ε : ℕ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => m.restrict Ω

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]
  {S : Scales Ω Y}

variable (b : Bond m) (c : C(Y × Y,ℝ)) (S : Scales Ω Y)


variable (u : X → C(Y,ℝ)) {a : ℝ}

def oscillator (n : ℕ) (x : X) := u x (S.P.phase (S.e n) x)

omit [FiniteDimensional ℝ X] [IsTopologicalAddGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [MeasurableSpace X] [BorelSpace X] in
theorem osc_cont (hu : Continuous u) (n : ℕ) : Continuous (oscillator S u n) :=
  continuous_eval.comp (hu.prodMk (S.P.phase_cont _))

def along (x : X) (n : ℕ) (z : X) :=
  Ω.indicator (oscillator S u n) (x + S.e n • z)

omit [FiniteDimensional ℝ X] [IsTopologicalAddGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] in
theorem along_meas (hu : Continuous u) (x : X) (n : ℕ) :
    Measurable (along S u x n) :=
  ((osc_cont S u hu n).measurable.indicator S.openSet.measurableSet).comp
    ((continuous_const.add (continuous_const.smul continuous_id)).measurable)

omit [FiniteDimensional ℝ X] [IsTopologicalAddGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [MeasurableSpace X] [BorelSpace X] in
theorem along_le (hb : ∀ x, ‖u x‖ ≤ a) (x : X) (n : ℕ) (z : X) :
    ‖along S u x n z‖ ≤ a := by
  by_cases h : x + S.e n • z ∈ Ω
  · rw [along,indicator_of_mem h]
    exact ((u _).norm_coe_le_norm _).trans (hb _)
  rw [along,indicator_of_notMem h,norm_zero]
  exact (norm_nonneg _).trans (hb x)

omit [FiniteDimensional ℝ X] [IsTopologicalAddGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [MeasurableSpace X] [BorelSpace X] in
theorem along_limit (hu : Continuous u) (x : X) (hx : x ∈ Ω) (z : X) :
    Tendsto (fun n => along S u x n z -
      shiftTest S (S.P.phase (S.e n) x) (u x) z) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => x + S.e n • z) atTop (𝓝 x) := by
    simpa using (S.vanish.smul (tendsto_const_nhds (x := z))).const_add x
  have h := ((hu.tendsto x).comp ht).sub_const (u x)
  rw [sub_self] at h
  have he : ∀ᶠ n in atTop, x + S.e n • z ∈ Ω :=
    ht.eventually (S.openSet.eventually_mem hx)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := h.norm
  rw [norm_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [he] with n hn
  dsimp only [Function.comp_apply,along,shiftTest]
  rw [indicator_of_mem hn,oscillator,S.P.phase_add (S.positive n).ne']
  exact (u (x + S.e n • z) - u x).norm_coe_le_norm _

omit
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem local_limit (hu : Continuous u) (hb : ∀ x, ‖u x‖ ≤ a) (x : X) (hx : x ∈ Ω) :
    Tendsto (fun n => kernel μ (shortKernel b c S n) (oscillator S u n) x -
      cellValue b c S (u x) (S.P.phase (S.e n) x)) atTop (𝓝 0) := by
  let y := fun n => S.P.phase (S.e n) x
  let f := fun n => along S u x n
  let g := fun n => shiftTest S (y n) (u x)
  let v := fun n z => f n z - g n z
  have h₁ (n) := along_meas S u hu x n
  have h₂ (n) := shift_meas S (y n) (u x)
  have hg (n z) : ‖g n z‖ ≤ a := ((u x).norm_coe_le_norm _).trans (hb x)
  let F := fun n => integrand b c S (y n) (v n)
  have hi (n) : kernel μ (shortKernel b c S n) (oscillator S u n) x -
      cellValue b c S (u x) (y n) = ∫ z, F n z ∂m := by
    have ha := integrand_int b c S (y n) (h₁ n) (along_le S u hb x n)
    have hd := integrand_int b c S (y n) (h₂ n) (hg n)
    rw [short_formula]
    change (∫ z, integrand b c S (y n) (f n) z ∂m) -
      (∫ z, integrand b c S (y n) (g n) z ∂m) = _
    rw [← integral_sub ha hd]
    simp only [F,integrand,v,f,g,mul_sub]
  have hl : Tendsto (fun n => ∫ z, F n z ∂m) atTop (𝓝 (∫ _z : X, (0:ℝ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => |b.g z| * (‖c‖ * (a+a))) ?_ (b.finite.abs.mul_const _) ?_ ?_
    · exact fun n => (integrand_meas b c S (y n) ((h₁ n).sub (h₂ n))).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun z => integrand_le b c S (y n) (v n) z
        ((norm_sub_le _ _).trans (add_le_add (along_le S u hb x n z) (hg n z)))
    · filter_upwards with z
      refine squeeze_zero_norm (fun n => integrand_le b c S (y n) (v n) z le_rfl) ?_
      simpa only [norm_zero,mul_zero] using
        (((along_limit S u hu x hx z).norm.const_mul ‖c‖).const_mul |b.g z|)
  rw [integral_zero] at hl
  exact hl.congr' (Eventually.of_forall fun n => (hi n).symm)

end NonLocalLib.Application.P10.Periodic.State
