module

public import NonLocalLib.Application.N16GainChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · A one-sided patch at each point of the closed domain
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

theorem boundary_patch {L : X →L[ℝ] ℝ} (hd : HasStrictFDerivAt f L x) (hn : L ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, y ∈ K ↔ f y ≤ 0) :
    ∃ R > 0, Fits K (ball x R) := by
  obtain ⟨a,ha,v,hv⟩ := aperture hn
  obtain ⟨R,hR,h₀,h₁⟩ := uniform_chart hd he ha
  obtain ⟨D,ho,hne,hD⟩ := small_cone hv (half_pos hR)
  refine ⟨R/2,half_pos hR,D,ho,hne,?_⟩
  intro w hw
  obtain ⟨hh,hh',hL⟩ := hD w hw
  refine ⟨hh,?_⟩
  intro t ht ht' y hy hy'
  have hy₀ : y ∈ ball x R := ball_subset_ball (by linarith : R/2 ≤ R) hy'
  have hz := retreat hy' hh' ht ht'
  apply (h₀ _ hz).mpr
  have h₂ := h₁ _ hy₀ _ hz
  rw [sub_sub_cancel,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg ht.le,
    Real.norm_eq_abs] at h₂
  have h₃ := (abs_le.mp h₂).1
  linarith only [h₃,(h₀ _ hy₀).mp hy,mul_lt_mul_of_pos_left hL ht]

theorem interior_patch (hx : x ∈ interior K) : ∃ R > 0, Fits K (ball x R) := by
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨R/2,half_pos hR,ball 0 (min 1 (R/2)),isOpen_ball,
    ⟨0,mem_ball_self (lt_min one_pos (half_pos hR))⟩,?_⟩
  intro v hv
  rw [mem_ball_zero_iff,lt_min_iff] at hv
  exact ⟨hv.1.le, fun _ ht ht' _ _ hy => hb (retreat hy hv.2 ht ht')⟩

/-- The defining function convention uses the sublevel side for the closure. -/
def SmoothBoundary (Ω : Set X) : Prop :=
  ∀ x ∈ frontier Ω, ∃ f : X → ℝ, ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ closure Ω ↔ f y ≤ 0

theorem SmoothBoundary.patch (hd : SmoothBoundary Ω) (hx : x ∈ closure Ω) :
    ∃ R > 0, Fits (closure Ω) (ball x R) := by
  by_cases h : x ∈ interior Ω
  · exact interior_patch (interior_mono subset_closure h)
  obtain ⟨f,hf,hn,he⟩ := hd x ⟨hx,h⟩
  exact boundary_patch
    (hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)) hn he

#print axioms SmoothBoundary.patch

end NonLocalLib.Application.N16.Gain
