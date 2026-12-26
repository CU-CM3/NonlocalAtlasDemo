module

public import NonLocalLib.Application.F5ContinueOscillation
public import NonLocalLib.Application.F5ContinueLiouville
public import NonLocalLib.Application.F5RoundTwoSlabs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, Theorem 6.8, passage to all scales

The open inputs are stated as separate properties of sequences of
fractional minimizers. One is a translated Harnack alternative. The
other is the interior derivative bound on the blow-up profiles, which
requires the viscosity passage and regularity theory. In particular,
the input contains neither the desired next slab nor a linear limit.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open Set Filter Topology Metric
open NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace Pointwise

variable {n : ℕ} {s α : ℝ} {E : Set (Space n)} {e : Space n} {u : Space n → ℝ}
  {A : ℕ → Set (Space n)} {k : ℕ → ℕ} {v : ℕ → Space n}
local notation "X" => Space n

def HarnackInput (n : ℕ) (s α : ℝ) :=
  ∀ (A : ℕ → Set (Space n)) (k : ℕ → ℕ) (v : ℕ → Space n),
    Tendsto k atTop atTop → (∀ j, Rescaled (A j) s α (k j)) →
      (∀ j, slab (A j) (v j) 1 (amplitude α (k j))) → TranslatedHarnack A v α k

def RegularityInput (n : ℕ) (s α : ℝ) :=
  ∀ (A : ℕ → Set (Space n)) (k : ℕ → ℕ) (v : ℕ → Space n),
    Tendsto k atTop atTop → (∀ j, Rescaled (A j) s α (k j)) →
      (∀ j, slab (A j) (v j) 1 (amplitude α (k j))) →
      ∀ e u, Profile A v α k e u → InteriorEstimate α u

theorem shadow_symmetric (e x w : X) : ⟪w,shadow e x⟫ = ⟪shadow e w,x⟫ := by
  rw [shadow,shadow,inner_sub_right,inner_sub_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_comm w e,mul_comm]

theorem profile_improves (ha : α < 1) (h : Profile A v α k e u)
    (hv : ∀ j, slab (A j) (v j) 1 (amplitude α (k j))) (hi : InteriorEstimate α u) :
    ∀ᶠ j in atTop, halfImproved (A j) α (k j) := by
  obtain ⟨w,hw⟩ := liouville hi ha h.zero
  let δ := (2:ℝ)^(-α)/2
  filter_upwards [h.near 1 one_pos δ (by unfold δ; positivity)] with j hj
  let S := edge (A j) ∩ ball (0:X) (1/2)
  have hw' : ⟪shadow (v j) w,v j⟫=0 := by
    rw [real_inner_comm]; exact perpendicular (hv j).1 w
  have ht : ∀ x ∈ S, ‖x‖ ≤ 1/2 →
      |⟪v j,x⟫ / amplitude α (k j) - ⟪shadow (v j) w,x⟫| ≤ δ := by
    intro x hx hr
    have h₁ := hj x hx.1 (by linarith)
    rw [hw,shadow_symmetric,Real.dist_eq] at h₁
    exact h₁.le
  obtain ⟨f,hf,hx⟩ := tilted (hv j).1 hw' (amp_pos α _) ht
  exact ⟨f,hf,fun x hx' hr => hx x ⟨hx',mem_ball_zero_iff.mpr hr⟩ hr.le⟩

variable [NeZero n]

theorem uniform_step (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α < s)
    (hh : HarnackInput n s α) (hi : RegularityInput n s α) :
    ∀ᶠ i in atTop, ∀ E : Set X, Rescaled E s α i → halfImproved E α i := by
  rw [eventually_atTop]
  by_contra! h
  choose k hk A hm hbad using h
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  choose v hv using fun j => (hm j).center
  have ho := oscillation hs hs' ha ht hm hv (hh A k v ht hm hv)
  obtain ⟨φ,hφ,e,u,hp⟩ := graph_limit hs hs' ha ht hm hv ho
  have hv' := fun j => hv (φ j)
  have he := hi (A ∘ φ) (k ∘ φ) (v ∘ φ) (ht.comp hφ.tendsto_atTop)
    (fun j => hm (φ j)) hv' e u hp
  obtain ⟨j,hj⟩ := (profile_improves (ha'.trans hs') hp hv' he).exists
  exact hbad (φ j) hj

-- claim: F5-t6-8@1
/-- The dyadic conclusion under the two outstanding analytic inputs.
Both the threshold and the inputs are uniform in the minimizing set. -/
theorem infinite_slabs (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α < s)
    (hh : HarnackInput n s α) (hi : RegularityInput n s α) :
    ∃ N : ℕ, ∀ E : Set X, MeasurableSet E → Minimal s (ball 0 1) E →
      (0:X) ∈ edge E → finiteFlat E α N → ∃ w : ℕ → X, ∀ i,
        slab E (w i) (((2:ℝ)^i)⁻¹) ((2:ℝ)^(-(i:ℝ)*(1+α))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_step hs hs' ha ha' hh hi)
  refine ⟨N,fun E he hm h₀ hf => ?_⟩
  have all (i : ℕ) : atScale E α i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rcases le_or_gt i N with h|h
      · exact hf i h
      obtain _|i := i
      · omega
      have hh' : finiteFlat E α i := fun j hj => ih j (Nat.lt_succ_of_le hj)
      exact unscale (hN i (by omega) _ (rescale_history ha he hm h₀ hh'))
  unfold atScale at all
  choose w hw using all
  exact ⟨w,fun i => by rw [← width_eq]; exact hw i⟩

#print axioms infinite_slabs

end NonLocalLib.Application.F5.Blowup
