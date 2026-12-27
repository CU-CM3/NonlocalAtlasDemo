module

public import NonLocalLib.Application.N16GainControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Recovering an exact directional Sobolev gain from finite tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

theorem eventual_bound {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ N, Integrable (f N)) (hn : ∀ N x, 0 ≤ f N x)
    (hb : ∀ N, (∫ x, f N x) ≤ B)
    (hg : Measurable g) (hp : ∀ x, 0 ≤ g x)
    (he : ∀ x, ∀ᶠ N in atTop, g x ≤ f N x) : Integrable g := by
  let q (N : ℕ) (x : X) := min (g x) (f N x)
  have hq (N : ℕ) (x : X) : 0 ≤ q N x := le_min (hp _) (hn _ _)
  have hi (N : ℕ) : Integrable (q N) := by
    have hm : AEStronglyMeasurable (q N) volume :=
      (hg.aemeasurable.min (hf N).aemeasurable).aestronglyMeasurable
    refine (hf N).mono' hm (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_of_nonneg (hq N x)]
    exact min_le_right _ _
  have hh (N : ℕ) : (∫ x,q N x) ≤ B :=
    (integral_mono (hi N) (hf N) (fun _ => min_le_right _ _)).trans (hb N)
  refine (E6Continue.bounded_ae hi hq hh tendsto_const_nhds hg ?_).1
  filter_upwards with x
  exact tendsto_const_nhds.congr' ((he x).mono fun N h => (min_eq_left h).symm)

theorem detection (hs : 0 < s) (ha : 0 < σ) (hu : Reg s U)
    (h : ∃ M : ℝ, ∀ N, energy s U (trial σ v N U) ≤ M) : Direction s σ v U := by
  obtain ⟨M,hm⟩ := h
  let f (i : ℕ) (x : X) := mass s U x + part s σ v U i x
  have hi (i : ℕ) : Integrable (part s σ v U i) :=
    energy_int hs.le hu (trial_reg hu _ _ _)
  have hb (i : ℕ) : (∫ x, f i x) ≤ total s U + M := by
    unfold f
    rw [integral_add hu.finite (hi i)]
    exact add_le_add le_rfl (hm i)
  apply eventual_bound (f := f) (fun i => hu.finite.add (hi i))
    (fun i x => add_nonneg (mass_nn _ _ _) (part_nn _ _ _ _ _ _)) hb
  · have h₁ := hu.meas
    have h₂ := P_meas (n := n) s
    fun_prop
  · intro x
    exact mul_nonneg (by positivity) (mul_nonneg (P_nn _ _) (sq_nonneg _))
  exact dominate ha hs.le v U

theorem shifted_estimate (hs : 0 < s) (hl : s < 1) (ha : 0 < σ) (hb : σ < 1/2)
    (hk : Mask κ) (hu : Reg s U) (hw : Reg s (conv κ U))
    (hv : ‖v‖ ≤ 1) (hc : 0 < c) (hf : Reg (σ-s) F)
    (hm : ∀ N, Measurable (conv κ (trial σ v N (conv κ U))))
    (he : ∀ N, energy s U (conv κ (trial σ v N (conv κ U))) =
      c * load F (conv κ (trial σ v N (conv κ U)))) :
    Direction s σ v (conv κ U) := by
  refine detection hs ha hw (uniform hs ha hb hv hw (localCost_pos hc κ)
    (B := size κ * total s U + c * total (σ-s) F) ?_)
  exact fun δ hd N => localized hs hl ha hb hk hu (trial_reg hw _ _ _) (hm N) hc hf (he N) hd

#print axioms shifted_estimate

end NonLocalLib.Application.N16.Gain
