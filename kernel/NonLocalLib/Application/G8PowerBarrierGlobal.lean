module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierUnique
public import NonLocalLib.Application.G8PowerBarrierFilling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · existence, uniqueness on all vertices and the estimate for every solution
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure (Debias.law f)] {Z : ℕ → X → Vec d}

variable [Fintype ι] [NeZero d] {M A U : ℝ} {Ω : Set (Vec d)}

def Every (z : ℕ → Vec d) (L : ι → Vec d) (g : ι → ℝ) (i : ι) (n : ℕ)
    (η : ℝ → ℝ) (h : ℝ) (γ : Vec d → ℝ) (α β C : ℝ) :=
  ∀ ζ, ζ ≠ ⊤ → ENNReal.ofReal (1+h^(-α)) ≤ ζ →
    let w := capped L γ ζ
    (∃ u, Barrier.solves z L g n η h w u) ∧
    ∀ u, Barrier.solves z L g n η h w u → FixedOnNodes z L g n η h w u ∧
      ∀ k, |u (node z L n k) - u (L i)| ≤
        C*(dist (node z L n k) (L i)^β + Real.sqrt n*h^((1:ℝ)+α/2))

omit [NeZero d] in
theorem everywhere (S : Sample P (Debias.law f) Z) (ho : IsOpen Ω)
    (hΩ : IsPreconnected Ω) (hu : Debias.law f Ωᶜ = 0)
    (hl : ∀ j, L j ∈ Ω) (hp : ∀ x ∈ Ω \ range L, 0 < γ x)
    (hη : Radial η B) (hη' : Voids.Profile η)
    {a C : ℝ} (ha : 0 < a) (hs : Thick (Debias.law f) Ω a h)
    (hh : 0 < h) (hn : 1 ≤ n*h^d) :
    P.real {ω | ¬ Every (fun l => Z l ω) L g i n η h γ α β C} ≤
      P.real {ω | ¬ Regular (fun l => Z l ω) L g i n η h γ α β M C} +
      n/a*Real.exp (-(a*n*h^d)) := by
  let U := {ω | ¬ Regular (fun l => Z l ω) L g i n η h γ α β M C}
  let V := {ω | ¬ Covered Ω (fun l => Z l ω) n h}
  apply le_trans _ ((measureReal_union_le (μ := P) U V).trans
    (add_le_add le_rfl (uncovered_bound S ho hu ha hs hh hn)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  by_contra hx
  obtain ⟨hr,hc⟩ := not_or.mp hx
  apply hω
  intro ζ hf hz w
  obtain ⟨⟨u,he,_⟩,ht⟩ := not_not.mp hr ζ hf hz
  refine ⟨⟨u,he⟩,?_⟩
  intro v hv
  have hm := fixed hΩ hl hp hh hη hη' i (not_not.mp hc) hf hz hv
  exact ⟨hm,ht v hv (.inr hm)⟩

end NonLocalLib.Application.G8.PowerBarrier
