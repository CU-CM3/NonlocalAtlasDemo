module

public import NonLocalLib.Application.P10StateWeakPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Past-time tests of the body force
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}
  {δ : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {t : ℝ}
local notation "τ" => Measure.restrict (volume : Measure ℝ) (Icc 0 t)


def untilTest (q : ℝ≥0∞) (t s : ℝ) (z : V) :
    Lp V q (volume.restrict (Icc 0 t)) :=
  ((memLp_const z).indicator (measurableSet_Icc (a := (0:ℝ)) (b := s)).nullMeasurableSet).toLp _

omit [NormedSpace ℝ V] [Fact (1 ≤ q)] in
theorem until_coe (s : ℝ) (z : V) :
    ⇑(untilTest q t s z) =ᵐ[τ] (Icc 0 s).indicator (fun _ => z) := MemLp.coeFn_toLp _

omit [NormedSpace ℝ V] [Fact (1 ≤ q)] in
theorem until_bound (s : ℝ) (z : V) :
    ‖untilTest q t s z‖ ≤ ‖z‖ * ‖(memLp_const (p := q) (μ := τ) (1:ℝ)).toLp _‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [until_coe (q := q) (t := t) s z,
    (memLp_const (p := q) (μ := τ) (1:ℝ)).coeFn_toLp] with r hr hone
  rw [hr,hone,norm_one,mul_one]
  by_cases h : r ∈ Icc 0 s <;> simp [h]

theorem until_pair [CompleteSpace V] (B : V →L[ℝ] V' →L[ℝ] ℝ)
    (f : Lp V p τ) (z : V') {s : ℝ} (hs : s ∈ Icc 0 t) :
    B.lpPairing τ p q f (untilTest q t s z) = B (primitive f s) z := by
  have hf : IntegrableOn (⇑f) (Icc 0 t) volume :=
    (Lp.memLp f).integrable (Fact.out : 1 ≤ p)
  have hi := hf.mono_set (Icc_subset_Icc_right hs.2)
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  have he : (∫ r, B (f r) (untilTest q t s z r) ∂τ) =
      ∫ r, (Icc 0 s).indicator (fun r => B (f r) z) r ∂τ := by
    apply integral_congr_ae
    filter_upwards [until_coe (q := q) (t := t) s z] with r hr
    rw [hr]
    by_cases h : r ∈ Icc 0 s <;> simp [h]
  rw [he,integral_indicator measurableSet_Icc,
    Measure.restrict_restrict_of_subset (Icc_subset_Icc_right hs.2)]
  have h := (B.flip z).integral_comp_comm hi
  rw [primitive,intervalIntegral.integral_of_le hs.1,← integral_Icc_eq_integral_Ioc]
  exact h

theorem until_map (F : U →L[ℝ] V) (s : ℝ) (z : U) :
    F.compLpL q τ (untilTest q t s z) = untilTest q t s (F z) := by
  apply Lp.ext
  filter_upwards [F.coeFn_compLpL (untilTest q t s z),
    until_coe (q := q) (t := t) s z,until_coe (q := q) (t := t) s (F z)] with r h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases h : r ∈ Icc 0 s <;> simp [h]

variable [CompleteSpace V] [CompleteSpace V'] [CompleteSpace Z]

theorem InTime.past {a : ℕ → Lp V p τ} {u : Lp Z p τ}
    (h : InTime D q a u) (hl : HasLift T) (ht : 0 ≤ t) :
    WeakPath D t (fun n => primitive (a n)) (primitive u) := by
  refine ⟨fun n => primitive_cont ht ((Lp.memLp (a n)).integrable (Fact.out : 1 ≤ p)),
    primitive_cont ht ((Lp.memLp u).integrable (Fact.out : 1 ≤ p)),?_,?_⟩
  · intro s hs z
    have h₁ := h (untilTest q t s z)
    simp_rw [until_map,until_pair _ _ _ hs] at h₁
    exact h₁
  · obtain ⟨c,hc⟩ := h.bounded hl
    let L := ‖(memLp_const (p := q) (μ := τ) (1:ℝ)).toLp _‖
    have hp₀ := (norm_nonneg _).trans (hc 0)
    refine ⟨c*L,fun n s hs => ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hp₀ (norm_nonneg _)) ?_⟩
    intro z
    rw [← until_pair (q := q) D.bulk (a n) z hs]
    apply ((D.bulk.lpPairing τ p q (a n)).le_of_opNorm_le (hc n) _).trans
    rw [mul_right_comm c L,mul_assoc]
    exact mul_le_mul_of_nonneg_left (until_bound _ _) hp₀

end NonLocalLib.Application.P10.Periodic.State
