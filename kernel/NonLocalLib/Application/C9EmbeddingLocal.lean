module

public import NonLocalLib.Application.C9EmbeddingSobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local Sobolev estimate in the recorded subcritical revision
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem unit_power {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    x^z ≤ 1+x := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h hz).trans (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_le h hz').trans (by rw [Real.rpow_one];linarith)

theorem restrict_size (ha : 1 ≤ a) (hab : a ≤ b) {Ω : Set X} (hΩ : volume Ω ≠ ⊤)
    (hi : InP b u) :
    MemLp u (ENNReal.ofReal a) (volume.restrict Ω) ∧
    (eLpNorm u (ENNReal.ofReal a) (volume.restrict Ω)).toReal ≤
      size b u * (1+(volume Ω).toReal) := by
  have hpa : 0 < a := one_pos.trans_le ha
  have hpb := hpa.trans_le hab
  have hp := ENNReal.ofReal_le_ofReal hab
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hi.aestronglyMeasurable.restrict (s:=Ω))
  rw [ENNReal.toReal_ofReal hpa.le,ENNReal.toReal_ofReal hpb.le,Measure.restrict_apply_univ] at h
  have he : 0 ≤ 1/a-1/b := sub_nonneg.mpr (one_div_le_one_div_of_le hpa hab)
  have h1 : 1/a-1/b ≤ 1 := by
    have h' := one_div_le_one_div_of_le one_pos ha
    linarith [show 0 < 1/b by positivity]
  have hj := (eLpNorm_mono_measure u (Measure.restrict_le_self (s:=Ω) (μ:=volume))).trans_lt
    hi.eLpNorm_lt_top
  have hk := ENNReal.mul_ne_top hj.ne (ENNReal.rpow_ne_top_of_nonneg he hΩ)
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hpa).ne').mpr
    (h.trans_lt (lt_top_iff_ne_top.mpr hk)),?_⟩
  have ht := ENNReal.toReal_mono hk h
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow] at ht
  exact ht.trans (mul_le_mul (ENNReal.toReal_mono hi.eLpNorm_ne_top
    (eLpNorm_mono_measure u Measure.restrict_le_self)) (unit_power ENNReal.toReal_nonneg he h1)
    (by positivity) (size_nn _ _))

variable [NeZero n] [Fact (1 ≤ ENNReal.ofReal r)]

omit [Fact (1 ≤ ENNReal.ofReal r)] in
theorem reciprocal (hr : 1 < r) :
    1 / starP n s r = 1 / r - s/n := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hp : 0 < r := one_pos.trans hr
  rw [starP,one_div,inv_div]
  field_simp

-- claim: C9-t3-3@2
/-- Only the revised subcritical statement, with a single bound for
all allowed q. Finite volume suffices even without boundedness. -/
theorem local_sobolev_revision (hs : 0 < s) (hl : s < 1) (hr : 1 < r)
    (hsub : s*r < n) {Ω : Set X} (hΩ : volume Ω ≠ ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, 1 ≤ q → 1/r-s/n < 1/q →
      ∀ u : X → ℝ, BesselRange s u (ENNReal.ofReal r) →
      ∃ z : Graph n r, Realizes s u z ∧ MemLp u (ENNReal.ofReal q) (volume.restrict Ω) ∧
        (eLpNorm u (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤ B * ‖z.snd‖ := by
  obtain ⟨C,hC,h⟩ := fractional_sobolev hs hl hr hsub
  refine ⟨C*(1+(volume Ω).toReal),by positivity,?_⟩
  intro q hq hlt u hu
  rw [← reciprocal hr] at hlt
  have hp := one_pos.trans (hr.trans (star_gt hr hs hsub))
  have hq' := (one_div_lt_one_div hp (one_pos.trans_le hq)).mp hlt
  obtain ⟨z,hz,hi,hb⟩ := h u hu
  obtain ⟨hj,he⟩ := restrict_size hq hq'.le hΩ hi
  refine ⟨z,hz,hj,he.trans ?_⟩
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

#print axioms local_sobolev_revision

end NonLocalLib.Application.C9.Embedding
