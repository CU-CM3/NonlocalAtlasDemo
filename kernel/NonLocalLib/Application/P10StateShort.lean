module

public import NonLocalLib.Application.P10StateBond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary-truncated short-range bonds at the microscopic scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure] [m.IsNegInvariant]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {Ω : Set X} [IsFiniteMeasure (m.restrict Ω)] {ε : ℕ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => m.restrict Ω

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]
  {S : Scales Ω Y}

variable (b : Bond m) (c : C(Y × Y,ℝ)) (S : Scales Ω Y)


omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] [NormedAddCommGroup X]
    [m.IsNegInvariant] [m.IsAddHaarMeasure] in
theorem weighted_bound {k a : X → X → ℝ} {r s : ℝ} (h : Bound m k r)
    (ha : Measurable (Function.uncurry a)) (hpos : 0 ≤ s)
    (hb : ∀ x y, |a x y| ≤ s) : Bound m (fun x y => k x y * a x y) (r * s + 1) := by
  have aux {f g : X → ℝ} (hf : Integrable (fun x => |f x|) m)
      (h₁ : (∫ x, |f x| ∂m) ≤ r) (hm : Measurable (fun x => f x * g x))
      (h₂ : ∀ x, |g x| ≤ s) :
      Integrable (fun x => |f x * g x|) m ∧ (∫ x, |f x * g x| ∂m) ≤ r*s+1 := by
    have h₃ (x) : |f x * g x| ≤ |f x| * s := (abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (h₂ x) (abs_nonneg _))
    have hi := hf.mul_const s
    have hj : Integrable (fun x => |f x * g x|) m :=
      hi.mono' hm.norm.aestronglyMeasurable (Eventually.of_forall fun x => by
        simpa using h₃ x)
    refine ⟨hj,(integral_mono hj hi h₃).trans ?_⟩
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right h₁ hpos).trans (le_add_of_nonneg_right zero_le_one)
  have hm := h.measurable.mul ha
  refine ⟨hm,add_pos_of_nonneg_of_pos (mul_nonneg h.positive.le hpos) one_pos,?_,?_⟩
  · exact fun x => aux (f := k x) (g := a x) (h.row x).1 (h.row x).2
      (hm.comp (measurable_const.prodMk measurable_id)) (hb x)
  · exact fun y => aux (f := fun x => k x y) (g := fun x => a x y)
      (h.column y).1 (h.column y).2 (hm.comp (measurable_id.prodMk measurable_const))
      (fun x => hb x y)

def shortKernel (n : ℕ) (x t : X) :=
  (b.dilate (S.positive n)).g (t-x) * c (S.P.phase (S.e n) x,S.P.phase (S.e n) t)

def cap := (b.size+1)*‖c‖+1

omit [IsFiniteMeasure (m.restrict Ω)] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [IsTopologicalAddGroup Y] in
theorem shortBound (n : ℕ) :
    Bound μ (shortKernel b c S n) (cap b c) := by
  have hm : Measurable (fun x : X × X =>
      c (S.P.phase (S.e n) x.1,S.P.phase (S.e n) x.2)) :=
    (c.continuous.comp (((S.P.phase_cont _).comp continuous_fst).prodMk
      ((S.P.phase_cont _).comp continuous_snd))).measurable
  unfold cap
  rw [← b.dilate_size (S.positive n)]
  exact weighted_bound ((b.dilate (S.positive n)).long Ω)
    (a := fun x t => c (S.P.phase (S.e n) x,S.P.phase (S.e n) t)) hm (norm_nonneg _)
    (fun _ _ => c.norm_coe_le_norm _)

def flipWeight (c : C(Y × Y,ℝ)) : C(Y × Y,ℝ) := ⟨fun z => c z.swap,
  c.continuous.comp continuous_swap⟩

omit [IsFiniteMeasure (m.restrict Ω)] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [IsTopologicalAddGroup Y] [CompactSpace Y] in
theorem short_flip (n : ℕ) (x t : X) :
    shortKernel b c S n x t = shortKernel b.reverse (flipWeight c) S n t x := by
  simp [shortKernel,Bond.dilate,Bond.reverse,flipWeight,← smul_neg]

/- Integrating on the original domain is equivalent to inserting its
indicator in bond coordinates. No use of `ρ(x,ξ) = ρ(x,-ξ)` is made here. -/
omit [IsFiniteMeasure (m.restrict Ω)] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [IsTopologicalAddGroup Y] [CompactSpace Y]
    [m.IsNegInvariant] in
theorem short_formula (n : ℕ) (f : X → ℝ) (x : X) :
    kernel μ (shortKernel b c S n) f x =
      ∫ z, b.g z * (c (S.P.phase (S.e n) x,S.P.phase (S.e n) x + S.P.proj z) *
        Ω.indicator f (x + S.e n • z)) ∂m := by
  let y := S.P.phase (S.e n)
  let g := fun t => c (y x,y t) * Ω.indicator f t
  have h : kernel μ (shortKernel b c S n) f x =
      ∫ t, (b.dilate (S.positive n)).g (t-x) * g t ∂m := by
    unfold kernel
    rw [← integral_indicator S.openSet.measurableSet]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ω <;> simp [ht,g,y,shortKernel,mul_assoc]
  rw [h,b.recenter (S.positive n)]
  simp only [g,y,S.P.phase_add (S.positive n).ne']

end NonLocalLib.Application.P10.Periodic.State
