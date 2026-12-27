module

public import NonLocalLib.Application.N16GainWeak
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Smooth boundary charts and the null boundary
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

open C7Weighted

variable {ℓ : (C9.Space n → ℝ) → ℝ}

open scoped Pointwise

/-- Bounded smooth domain, with local defining functions nonpositive
on the closed side and vanishing along the boundary. -/
structure Smooth (Ω : Set X) : Prop where
  opened : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  chart : ∀ x ∈ frontier Ω, ∃ f : X → ℝ, ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, (y ∈ closure Ω ↔ f y ≤ 0) ∧ (y ∈ frontier Ω → f y = 0)

theorem Smooth.boundary (hd : Smooth Ω) : SmoothBoundary Ω := by
  intro x hx
  obtain ⟨f,hf,hn,he⟩ := hd.chart x hx
  exact ⟨f,hf,hn,he.mono (fun _ h => h.1)⟩

theorem level_null {L : X →L[ℝ] ℝ} (hm : MeasurableSet S)
    (hv : a*‖v‖ < L v) (h : ∀ y ∈ S, ∀ z ∈ S, L (y-z) ≤ a*‖y-z‖) :
    volume S = 0 := by
  by_contra h₀
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos volume S hm (pos_of_ne_zero h₀))
  obtain ⟨D,_,⟨w,hw⟩,hD⟩ := small_cone hv hR
  obtain ⟨_,h₁,h₂⟩ := hD _ hw
  obtain ⟨y,hy,z,hz,he⟩ := Set.mem_sub.mp (hb (mem_ball_zero_iff.mpr h₁))
  exact h₂.not_ge (he ▸ h y hy z hz)

theorem Smooth.near_null (hd : Smooth Ω) (hx : x ∈ frontier Ω) :
    ∃ S ∈ 𝓝[frontier Ω] x, volume S = 0 := by
  obtain ⟨f,hf,hn,he⟩ := hd.chart x hx
  obtain ⟨a,ha,v,hv⟩ := aperture hn
  obtain ⟨R,hR,_,hL⟩ := uniform_chart
    (hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp))
    (he.mono (fun _ h => h.1)) ha
  obtain ⟨r,hr,he'⟩ := Metric.mem_nhds_iff.mp he
  let S := ball x R ∩ ball x r ∩ frontier Ω
  have hm : MeasurableSet S :=
    (measurableSet_ball.inter measurableSet_ball).inter isClosed_frontier.measurableSet
  refine ⟨S,inter_mem (mem_nhdsWithin_of_mem_nhds
    (inter_mem (ball_mem_nhds x hR) (ball_mem_nhds x hr))) self_mem_nhdsWithin,
    level_null hm hv ?_⟩
  rintro y ⟨⟨hy,hy'⟩,hyf⟩ z ⟨⟨hz,hz'⟩,hzf⟩
  have h := hL y hy z hz
  rw [(he' hy').2 hyf,(he' hz').2 hzf,sub_zero,zero_sub,norm_neg] at h
  exact (Real.le_norm_self _).trans h

theorem Smooth.null (hd : Smooth Ω) : volume (frontier Ω) = 0 := by
  have h := hd.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  exact h.induction_on (p := fun S => volume S = 0) (measure_empty)
    (fun _ _ hi ht => measure_mono_null hi ht)
    (fun _ _ => measure_union_null) (fun _ => hd.near_null)

#print axioms Smooth.null

end NonLocalLib.Application.N16.Gain
