module

public import NonLocalLib.Application.F4GradientIterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, C¹,α estimates for the two kernel classes

The full-kernel translation condition is used in both cases. The
fractional theorem is obtained by taking the perturbation equal to
zero. The radius and exponent are fixed before the translation bound.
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


variable {α β A B C D E M R r d L κ a b s σ : ℝ}
  {u v f g q : Space n → ℝ} {x y z h k : Space n} {Ω : Set (Space n)}
  {K : Set (Space n → ℝ)} {W : Space n → ℝ} {I : Operator n}

open NonLocalLib.Kernel.Fractional

/-- The bounds (13.1), in the normalization of equation (2.3).
The common envelope and symmetry are part of the standing hypotheses
on the class of linear operators in Section 3. -/
def FractionalBounds (a b σ : ℝ) (K : Set (X → ℝ)) :=
  ∀ p ∈ K, ∀ᵐ z ∂vol, (2-σ)*a*weight σ z ≤ p z ∧ p z ≤ (2-σ)*b*weight σ z

theorem unperturbed (hen : Envelope K W) (hb : FractionalBounds a b σ K) :
    Perturbed a b σ 0 K := by
  refine ⟨hen.nonempty,?_⟩
  intro p hp
  obtain ⟨hm,_,hpos⟩ := hen.kernels _ hp
  exact ⟨hm,ae_of_all _ (fun z => (hpos z).1),fun _ => 0,integrable_zero _ _ _,
    by simp,by simpa using hb p hp⟩

theorem GradientBound.weaken (h : GradientBound α A u Ω) (hle : A ≤ B) :
    GradientBound α B u Ω := by
  obtain ⟨D,E,M,hD,hE,hM,hb,h₁,h₂⟩ := h
  exact ⟨D,E,M,hD,hE,hM,hb.trans hle,h₁,h₂⟩

-- claim: F4-t14-4@1
/-- Theorem 14.4, PDF p. 41. Use (14.2) on the full kernel and the
signed integrable perturbation (14.3)–(14.5). Ellipticity includes
the standing envelope (3.6) and the translation convention on p. 7.
The estimate bounds the full derivative norm and its Hölder seminorm. -/
theorem perturbed_gradient (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ d > (0:ℝ), ∃ α ∈ Ioo (0:ℝ) 1, ∀ κ : ℝ, 0 ≤ κ → ∀ L : ℝ, 0 ≤ L →
    ∃ C > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ K : Set (Space n → ℝ), ∀ W : Space n → ℝ,
      Envelope K W → Perturbed a b σ κ K → ShiftControl K d L →
      ∀ I : Operator n, Elliptic I K → ∀ B : ℝ, ∀ u : Space n → ℝ,
      (∀ z, |u z| ≤ B) → Solution I u (ball 0 1) →
      GradientBound α (C * (B + |I (fun _ => 0) 0|)) u (ball 0 (1/2)) := by
  obtain ⟨α,hα,D,hD,he⟩ := holder_pair n ha hab hs
  obtain ⟨j,d,hd,hj,hr⟩ := radius_choice hα.1
  have hh : α/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos hα.1,by linarith [hα.2]⟩
  refine ⟨d,hd.1,α/2,hh,?_⟩
  intro κ hκ L hL
  obtain ⟨E,hE,hp⟩ := final_pair (n := n) (a := a) (b := b) he hα ha hab hs hD
    hd.1 hd.2 hκ hL j hj hr
  have hnn := remBound_nonneg hh.1 hE.le
  have hc : 0 < 3+3*remBound (α/2) E+E := by positivity
  refine ⟨_,hc,?_⟩
  intro σ hσ K W hen hk ht I hi B u hb hu
  have hmix := hp σ hσ K W hen hk ht I hi B u hb hu
  have hcont := fun z (hz : z ∈ ball (0:Space n) (1/2)) =>
    hu.continuous z (ball_subset_ball (by norm_num) hz)
  exact (mixed_gradient hmix hcont hE hh.1 hb).weaken
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hc.le)

-- claim: F4-t13-1@1
/-- Theorem 13.1, PDF pp. 37–39. In (13.1)–(13.2) the radius d and
the exponent are uniform for all orders above the prescribed positive
lower bound. The final constant can depend on the translation bound. -/
theorem fractional_gradient (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ d > (0:ℝ), ∃ α ∈ Ioo (0:ℝ) 1, ∀ L : ℝ, 0 ≤ L →
    ∃ C > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ K : Set (Space n → ℝ), ∀ W : Space n → ℝ,
      Envelope K W → FractionalBounds a b σ K → ShiftControl K d L →
      ∀ I : Operator n, Elliptic I K → ∀ B : ℝ, ∀ u : Space n → ℝ,
      (∀ z, |u z| ≤ B) → Solution I u (ball 0 1) →
      GradientBound α (C * (B + |I (fun _ => 0) 0|)) u (ball 0 (1/2)) := by
  obtain ⟨d,hd,α,hα,h⟩ := perturbed_gradient n ha hab hs
  refine ⟨d,hd,α,hα,?_⟩
  intro L hL
  obtain ⟨C,hC,hp⟩ := h 0 le_rfl L hL
  exact ⟨C,hC,fun σ hσ K W hen hk => hp σ hσ K W hen (unperturbed hen hk)⟩

#print axioms perturbed_gradient
#print axioms fractional_gradient

end NonLocalLib.Application.F4.Weak
