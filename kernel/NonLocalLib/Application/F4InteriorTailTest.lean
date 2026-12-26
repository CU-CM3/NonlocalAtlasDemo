module

public import NonLocalLib.Application.F4InteriorKernels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the viscosity version of the perturbation bound

A prescribed local test need not be bounded by the bound on u.
We shrink the test patch, use a vanishing slack there and compare
the two ordinary extremal integrals before taking the limit.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v q : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {κ : ℝ} {k W : Space n → ℝ} {K : Set (Space n → ℝ)}

/-- Infimum of the linear actions, equivalently the negative upper
extremal on the negative function. -/
def minus (K : Set (X → ℝ)) (u : X → ℝ) (x : X) := -plus K (-u) x

theorem minus_eq_inf (K : Set (X → ℝ)) (u : X → ℝ) (x : X) :
    minus K u x = sInf ((fun k => linear k u x) '' K) := by
  have hn (k : X → ℝ) : linear k (-u) x = -linear k u x := by
    have he : Viscosity.jump (-u) x = fun z => -Viscosity.jump u x z := by
      ext z
      simp only [Viscosity.jump,Pi.neg_apply]
      ring
    simp only [linear,he,mul_neg,integral_neg]
  rw [minus,plus,← Real.sInf_neg,← Set.image_neg_eq_neg,Set.image_image]
  simp only [hn,neg_neg]

theorem upper_negative (h : LowerTests (minus K) u (fun _ => C) Ω) :
    UpperTests (plus K) (-u) (fun _ => -C) Ω := by
  intro x hx r hr hd q hq he ht
  have h' := h _ hx _ hr hd (-q) hq.neg (by simp [he])
    (fun z hz hz' => by simpa using neg_lt_neg (ht z hz hz'))
  have heq : patch (-u) q x r = -patch u (-q) x r := by
    ext z
    simp [patch]
    split <;> simp
  rw [heq]
  exact neg_le.mp h'

theorem shrink_patch {d : ℝ} (hd : d ≤ r) (he : q x = u x)
    (ht : ∀ z, dist z x < r → z ≠ x → u z < q z) (z : X) :
    patch u q x d z ≤ patch u q x r z := by
  unfold patch
  split
  next hz => rw [ite_eq_left (hz.trans_le hd)]
  split
  next hz =>
    by_cases h : z = x
    · rw [h,he]
    exact (ht z hz h).le
  exact le_rfl

theorem Perturbed.tests [NeZero n] (hk : Perturbed a b σ κ K)
    (hs : 0 < σ) (hσ : σ < 2) (ha : 0 < a) (hab : a ≤ b)
    (hu : Datum u) (hbnd : ∀ w, |u w| ≤ B)
    (h : UpperTests (plus K) u (fun _ => -C) Ω) :
    UpperTests (extremal b a σ) u (fun _ => -(C+4*B*κ)) Ω := by
  intro x hx r hr hd q hq he ht
  suffices hh : ∀ ε > (0:ℝ), -C ≤ extremal b a σ (patch u q x r) x + 4*(B+ε)*κ by
    have hl : Tendsto (fun ε => extremal b a σ (patch u q x r) x + 4*(B+ε)*κ) (𝓝[>] 0)
        (𝓝 (extremal b a σ (patch u q x r) x + 4*(B+0)*κ)) :=
      (show Continuous (fun ε => extremal b a σ (patch u q x r) x + 4*(B+ε)*κ)
        by fun_prop).continuousAt.continuousWithinAt
    have hlim := ge_of_tendsto hl (show ∀ᶠ ε : ℝ in 𝓝[>] 0,
      -C ≤ extremal b a σ (patch u q x r) x + 4*(B+ε)*κ by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hh ε hε)
    linarith
  intro ε hε
  have hq' := (hq.contDiffAt (closedBall_mem_nhds x hr)).continuousAt.abs
  have hb : |q x| < B+ε := by rw [he]; exact (hbnd _).trans_lt (lt_add_of_pos_right _ hε)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (hq'.eventually (gt_mem_nhds hb))
  let d := min δ r
  have hd' : 0 < d := lt_min hδ hr
  have hsub : closedBall x d ⊆ closedBall x r := closedBall_subset_closedBall (min_le_right _ _)
  have hq'' := hq.mono hsub
  have ht' : ∀ z, dist z x < d → z ≠ x → u z < q z :=
    fun z hz => ht z (hz.trans_le (min_le_right _ _))
  have hp := h _ hx _ hd' (hsub.trans hd) q hq'' he ht'
  have hbb : ∀ z, |patch u q x d z| ≤ B+ε := by
    intro z
    unfold patch
    split
    next hz =>
      have hz' : |q z| < B+ε := hδ' (mem_ball.mpr (hz.trans_le (min_le_left _ _)))
      exact hz'.le
    exact (hbnd z).trans (le_add_of_nonneg_right hε.le)
  have hp' := hk.plus_le hs hσ ha hab (patch_data hu hq'') (patch_smooth hq'' hd' _) hbb
  refine (hp.trans hp').trans (add_le_add ?_ le_rfl)
  exact extremal_mono (ha.trans_le hab) ha hσ
    (integrable_lower hs hσ (patch_data hu hq'') (patch_smooth hq'' hd' _) _ _)
    (integrable_lower hs hσ (patch_data hu hq) (patch_smooth hq hr _) _ _)
    (by simp [patch,hd',hr]) (shrink_patch (min_le_right _ _) he ht)

#print axioms Perturbed.tests

theorem negative_data (hu : Datum u) : Datum (-u) := by
  obtain ⟨D,hD,hd⟩ := hu.finite
  exact ⟨hu.meas.neg,D,hD,fun z => by simpa using hd z⟩

theorem lower_from_upper (h : UpperTests (extremal b a σ) (-u) (fun _ => -C) Ω) :
    LowerTests (extremal a b σ) u (fun _ => C) Ω := by
  intro x hx r hr hd q hq he ht
  have h' := h _ hx _ hr hd (-q) hq.neg (by simp [he])
    (fun z hz hz' => neg_lt_neg (ht z hz hz'))
  have heq : patch (-u) (-q) x r = -patch u q x r := by
    ext z
    simp [patch]
    split <;> simp
  rw [heq,reflect_extremal] at h'
  exact neg_le_neg_iff.mp h'

theorem HolderBound.weaken {α L S : ℝ} (h : HolderBound α L u Ω) (hle : L ≤ S) :
    HolderBound α S u Ω := by
  obtain ⟨D,E,hD,hE,hDE,h₁,h₂⟩ := h
  exact ⟨D,E,hD,hE,hDE.trans hle,h₁,h₂⟩

-- claim: F4-t14-3@1
/-- Theorem 14.3, PDF p. 40. The exponent is fixed before κ.
The perturbations can be signed, with uniform integral norm at most κ. -/
theorem perturbed_holder (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ κ : ℝ, 0 ≤ κ → ∃ D > (0:ℝ), ∀ σ ∈ Ico s 2,
      ∀ K : Set (Space n → ℝ), Perturbed a b σ κ K →
      ∀ C : ℝ, 0 ≤ C → ∀ B : ℝ, ∀ u : Space n → ℝ, Measurable u →
      (∀ z, |u z| ≤ B) → (∀ z ∈ ball (0:Space n) 1, ContinuousAt u z) →
      LowerTests (minus K) u (fun _ => C) (ball 0 1) →
      UpperTests (plus K) u (fun _ => -C) (ball 0 1) →
      HolderBound α (D*(B+C)) u (ball 0 (1/2)) := by
  obtain ⟨α,hα,D,hD,h⟩ := interior_holder n ha hab hs
  refine ⟨α,hα,?_⟩
  intro κ hκ
  refine ⟨D*(1+4*κ),by positivity,?_⟩
  intro σ hσ K hk C hC B u hm hb hc hl hh
  have hu := datum_of_bound hm hb
  have hB := (abs_nonneg _).trans (hb 0)
  have hh' := hk.tests (hs.trans_le hσ.1) hσ.2 ha hab hu hb hh
  have hl' := lower_from_upper (hk.tests (hs.trans_le hσ.1) hσ.2 ha hab (negative_data hu)
    (fun z => by simpa using hb z) (upper_negative hl))
  refine (h σ hσ (C+4*B*κ) (by positivity) B u hm hb hc hl' hh').weaken ?_
  linarith [mul_nonneg (mul_nonneg hD.le hκ) hC]

#print axioms perturbed_holder

end NonLocalLib.Application.F4.Weak
