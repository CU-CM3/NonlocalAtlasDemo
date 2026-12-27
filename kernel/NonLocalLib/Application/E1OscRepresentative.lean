module

public import NonLocalLib.Application.E1OscValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · A single representative for all the balls
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

def Shrinks (μ : Measure E) (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ o ∈ Ω, ∀ ε > (0:ℝ), ∃ r > (0:ℝ), RangeAt μ u o r ε

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem local_ae (μ : Measure E) (Ω : Set E) (P : E → Prop)
    (h : ∀ o ∈ Ω, ∃ r > (0:ℝ), ∀ᵐ x ∂μ.restrict (ball o r), P x) :
    ∀ᵐ x ∂μ.restrict Ω, P x := by
  have h₀ (o : Ω) : ∃ r : ℝ, 0 < r ∧ ∀ᵐ x ∂μ.restrict (ball (o:E) r), P x :=
    h _ o.property
  choose r hr hp using h₀
  let B : Ω → Set E := fun x => ball (x:E) (r x)
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable B (fun _ => isOpen_ball)
  have hi : Ω ⊆ ⋃ i, B i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  rw [← he] at hi
  exact ae_mono (Measure.restrict_mono hi le_rfl)
    ((ae_restrict_biUnion_iff B hs P).mpr (fun i _ => hp i))

theorem Shrinks.equal (h : Shrinks μ Ω u) : precise μ u =ᵐ[μ.restrict Ω] u := by
  have he : ∀ᵐ x ∂μ.restrict Ω, |precise μ u x-u x| ≤ 0 := by
    apply remove_slack
    intro ε he
    apply local_ae
    intro o ho
    obtain ⟨r,hr,c,hc⟩ := h o ho (ε/2) (half_pos he)
    refine ⟨r,hr,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball,hc] with x hx hx'
    have h₀ := abs_le.mp (point_value hc hx)
    rw [abs_le] at hx' ⊢
    constructor <;> linarith
  filter_upwards [he] with x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hx)

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Shrinks.continuous (h : Shrinks μ Ω u) : ContinuousOn (precise μ u) Ω := by
  intro o ho
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨r,hr,h₀⟩ := h o ho (ε/3) (by positivity)
  refine ⟨r,hr,fun {x} hx => ?_⟩
  rw [Real.dist_eq]
  exact (h₀.points (mem_ball.mpr hx) (mem_ball_self hr)).trans_lt (by linarith)

#print axioms Shrinks.equal

end NonLocalLib.Application.E1.Osc
