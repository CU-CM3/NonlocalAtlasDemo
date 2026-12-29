module
public import NonLocalLib.Kernel.CompactFurther
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A compactness criterion for measured projections at varying scales
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}
variable {μ : Measure E} [IsFiniteMeasure μ] {A : E → F} {x : E}
variable {v : ℕ → Lp F 2 (volume.restrict U)} {c : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [IsFiniteMeasure μ] in
theorem SmallShifts.along (hs : SmallShifts μ U A u) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : SmallShifts μ U A (u ∘ φ) := by
  intro a ha
  obtain ⟨r,hr,t,ht,hl,he⟩ := hs a ha
  exact ⟨r,hr,t ∘ φ,fun n => ht _,hl.comp hφ,hφ.eventually he⟩

theorem Frame.tested_cauchy (h : Frame μ A) [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hz : ∀ n y, y ∉ U → u n y = 0)
    (hu : ∀ n, Measurable (u n)) (hM : 0 ≤ M) (hb : ∀ n, ∀ᵐ y, ‖u n y‖ ≤ M)
    (hw : Tested U u)
    (hc : 0 < c) (hc' : ∀ y, c * ‖y‖^2 ≤ ∫ ξ, ⟪y,A ξ⟫^2 ∂μ)
    (hs : SmallShifts μ U A u) (he : ∀ n, u n =ᵐ[volume.restrict U] ⇑(v n)) :
    CauchySeq v := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := eventually_atTop.1 (h.small_distance hU hz hu hM hb hw hc hc' hs
    (sq_pos_of_pos hε))
  refine ⟨max p.1 p.2, fun m hm n hn => ?_⟩
  have hq := hp (m,n) ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩
  have hd : dist (v m) (v n)^2 = ∫ x in U, ‖u m x-u n x‖^2 := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he m, he n, Lp.coeFn_sub (v m) (v n)] with x h₁ h₂ h₃
    rw [real_inner_self_eq_norm_sq,h₁,h₂,h₃]
    rfl
  exact lt_of_not_ge fun h => hq.not_ge
    (hd ▸ pow_le_pow_left₀ hε.le h 2 : ε^2 ≤ ∫ x in U, ‖u m x-u n x‖^2)

#print axioms SmallShifts.along
#print axioms Frame.tested_cauchy

end NonLocalLib.Kernel.Observation
