module

public import NonLocalLib.Application.N16GainBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Compact induction for localized gains on overlapping patches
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

variable {u w f φ ψ : C9.Space n → ℝ}
open E6Continue.Spectral

variable {K S T : Set (C9.Space n)}

theorem basic_zero : Basic (0 : X → ℝ) := by
  exact ⟨measurable_const,integrable_zero _ _ _,MemLp.zero⟩

theorem H_zero (a : ℝ) : H a (0 : X → ℝ) := by
  have h : hat (0 : X → ℝ) = 0 := by
    ext1 ξ
    simp [hat,Real.fourier_eq,complexify]
  rw [H,h]
  refine ⟨measurable_const,?_⟩
  rw [show mass a (0 : X → ℂ) = 0 by ext1 x; simp [mass]]
  exact integrable_zero _ _ _

/-- A smooth factor equal to one on a set with a gain for every further
smooth multiplier. The auxiliary factor permits compact induction. -/
def Covered (a : ℝ) (u : X → ℝ) (S : Set X) :=
  ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ S, g x = 1) ∧
    ∀ f : X → ℝ, ContDiff ℝ ∞ f → Basic (g*f*u) ∧ H a (g*f*u)

theorem covered_empty (u : X → ℝ) (a : ℝ) : Covered a u ∅ := by
  refine ⟨0,contDiff_const,by simp,fun f _ => ?_⟩
  rw [zero_mul, zero_mul]
  exact ⟨basic_zero,H_zero _⟩

theorem Covered.mono (ht : Covered a u T) (h : S ⊆ T) : Covered a u S := by
  obtain ⟨g,hd,he,hg⟩ := ht
  exact ⟨g,hd,fun _ hx => he _ (h hx),hg⟩

theorem Covered.union (hs : Covered a u S) (ht : Covered a u T) : Covered a u (S ∪ T) := by
  obtain ⟨g,hd,he,hg⟩ := hs
  obtain ⟨h,hd',he',hh⟩ := ht
  refine ⟨g+h*(1-g),hd.add (hd'.mul (contDiff_const.sub hd)),?_,?_⟩
  · rintro x (hx|hx)
    · simp [he x hx]
    simp [he' x hx]
  intro f hf
  obtain ⟨hb,hb'⟩ := hg f hf
  obtain ⟨hc,hc'⟩ := hh ((1-g)*f) ((contDiff_const.sub hd).mul hf)
  rw [add_mul,add_mul,mul_assoc h (1-g) f]
  exact ⟨hb.add hc, H.add hb hc hb' hc'⟩

theorem Covered.result (hu : Covered a u K) (hs : Supported K u) : H a u := by
  obtain ⟨g,_,he,hg⟩ := hu
  have e : g*1*u = u := by
    ext1 x
    by_cases hx : x ∈ K
    · simp [he x hx]
    simp [hs _ hx]
  rw [← e]
  exact (hg 1 contDiff_const).2

end NonLocalLib.Application.N16.Gain
