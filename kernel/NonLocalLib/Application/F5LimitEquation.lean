module

public import NonLocalLib.Application.F5LimitPass
public import NonLocalLib.Application.F5LimitInfinity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limiting profile solves both one-sided inequalities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
local notation "μH" => (volume : Measure H)
local notation "prodV" => (Measure.prod (volume : Measure H) (volume : Measure ℝ))
variable {A : ℕ → Set (Space n)} {v : ℕ → Space n} {k : ℕ → ℕ}
variable {G : ℕ → Set (Space n)} {P Q Z : ℕ → Space n}
variable [NeZero n] [Nontrivial H]

theorem Family.sub (h : Family s α A v k e u) (m : Frame e L)
    (hu : ∀ z, u z = u (Blowup.shadow e z)) : Planar.Sub s (u ∘ L) := by
  intro p b B hb ha ε he
  obtain ⟨r,hr,K,T,hk⟩ := h.estimate m hu hb ha
  have h₁ : Tendsto (fun t => K*t^(1-s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hs := h.below
    have hl := (Real.continuous_rpow_const (by linarith : 0 ≤ 1-s)).tendsto (0:ℝ)
    simpa [Real.zero_rpow (by linarith : 1-s ≠ 0)] using
      (hl.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).const_mul K
  have h₂ := far_zero h.positive h.below h.exp_pos.le h.exp_lt
    (h.cont.comp L.continuous) (graph_grows h.growth L) p
  have h₃ := Planar.power_vanish (K:=T) (sub_neg.mpr h.exp_lt)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,h₁.eventually (eventually_lt_nhds he),
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht hl htr
  have hh := le_of_tendsto_of_tendsto (h₃.const_add (K*t^(1-s))).neg
    (h₂.const_sub (Planar.tail s t (u ∘ L) p)) (by
      filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop t] with R hR hr'
      exact hk t ht htr R hR hr')
  linarith

theorem Family.equation (h : Family s α A v k e u) (m : Frame e L)
    (hu : ∀ z, u z = u (Blowup.shadow e z)) : Planar.Harmonic s α (u ∘ L) := by
  refine ⟨h.cont.comp L.continuous,graph_grows h.growth L,h.sub m hu,?_⟩
  have hu' : ∀ z, (-u) z = (-u) (Blowup.shadow (-e) z) := by
    intro z
    rw [Pi.neg_apply,Pi.neg_apply,shadow_neg,← hu]
  exact h.flip.sub m.reverse hu'

#print axioms Family.equation

end NonLocalLib.Application.F5.Passage
