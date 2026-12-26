module

public import NonLocalLib.Application.G8ContinueNested
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exploiting the strictly positive exponent α + 2 − d
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
open Real NonLocalLib.Kernel.Campanato
variable [Nontrivial E] {Ω : Set E} {u v γ : E → ℝ} {G H : E → E →L[ℝ] ℝ}
  {s a L R : ℝ}


theorem uniform_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    (ha : 0 ≤ a) (had : (finrank ℝ E : ℝ) < a+2) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ u G, Weighted μ (ball 0 R) (power a) u G →
      trace μ u 0 = 0 → ∀ r, 0 < r → r ≤ R →
      mass μ R (a+2) r u ≤ C * energy μ (ball 0 R) (power a) G := by
  have he := sub_pos.mpr had
  let e := a+2-(finrank ℝ E : ℝ)
  have hsmall : Tendsto (fun s : ℝ => s^e) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_rpow (show e ≠ 0 from he.ne')] using h.rpow_const (p := e) (Or.inr he.le)
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hone : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)
  obtain ⟨s,hs,hst,hq⟩ := (hpos.and (hone.and
    (hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))))).exists
  have hq' : 8*s^e ≤ 1/2 := by linarith [show s^e < 1/16 from hq]
  let D := decayC μ a 1
  have hd : 0 ≤ D := by
    have := unit_pos μ
    unfold D decayC capacity
    positivity
  let A := s^(a+2)
  let B := (s ^ finrank ℝ E)⁻¹
  have hp : 0 < A := rpow_pos_of_pos hs _
  have hb : 0 < B := by unfold B; positivity
  refine ⟨16*B + A⁻¹*D,by positivity,?_⟩
  intro R hR u G U ht r hr hrR
  have h₂ : 0 ≤ a+2 := by linarith
  let V := energy μ (ball 0 R) (power a) G
  have hv := zero_mass (origin μ ha hR) U had ht hr hrR
  have htail : ((s*r)^(a+2))⁻¹ * (∫ x in ball 0 r, u x^2 ∂μ) ≤
      A⁻¹ * D * V := by
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((s*r)^(a+2))⁻¹)).trans_eq
    unfold A D V
    rw [mul_rpow hs.le hr.le]
    have := rpow_pos_of_pos hr (a+2)
    field_simp
  have hm : 0 ≤ mass μ R (a+2) (s*r) u :=
    integral_nonneg fun x => mul_nonneg (shell_pos x _ (mul_pos hs hr)).le (sq_nonneg _)
  have h₁ := (compare U ha hs hst hr).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq' hm))
  have h₃ := (nested_mass U.value h₂ hs hr hrR).trans (add_le_add le_rfl htail)
  unfold B
  unfold V at *
  linarith only [h₁,h₃]

end NonLocalLib.Application.G8.Balls
