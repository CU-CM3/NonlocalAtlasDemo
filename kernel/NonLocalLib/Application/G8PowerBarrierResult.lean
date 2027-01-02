module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a uniform label estimate for the finite weighted graph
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

def FixedOnNodes (z : ℕ → Vec d) (L : ι → Vec d) (g : ι → ℝ) (n : ℕ)
    (η : ℝ → ℝ) (h : ℝ) (w : Vec d → ℝ≥0∞) (u : Vec d → ℝ) :=
  ∀ v, Barrier.solves z L g n η h w v → ∀ k, u (node z L n k) = v (node z L n k)

def Regular (z : ℕ → Vec d) (L : ι → Vec d) (g : ι → ℝ) (i : ι) (n : ℕ)
    (η : ℝ → ℝ) (h : ℝ) (γ : Vec d → ℝ) (α β M C : ℝ) :=
  ∀ ζ, ζ ≠ ⊤ → ENNReal.ofReal (1+h^(-α)) ≤ ζ →
    let w := capped L γ ζ
    (∃ u, Barrier.solves z L g n η h w u ∧ bounded z L n u M) ∧
    ∀ u, Barrier.solves z L g n η h w u →
      bounded z L n u M ∨ FixedOnNodes z L g n η h w u →
      ∀ k, |u (node z L n k) - u (L i)| ≤
        C*(dist (node z L n k) (L i)^β + Real.sqrt n*h^((1:ℝ)+α/2))

-- claim: G8-t4-1@2
/-- The estimate at the chosen label holds simultaneously at all vertices,
for all finite caps above the threshold and all solutions in the prescribed
value range. A solution in that range always exists. This includes the
unqualified solution whenever the values are unique on the graph. -/
theorem label_regularity (S : Sample P (Debias.law f) Z) (hf : Measurable f)
    (hU : 0 < U) (hu : ∀ᵐ y ∂volume, f y ≤ U)
    (ho : IsOpen Ω) (hl : ∀ j, L j ∈ Ω) (hi : Function.Injective L)
    (hγ : ContinuousOn γ (Ω \ range L)) (H : Local L i γ f R p α b F D)
    (hη : Radial η B) (hη' : Voids.Profile η) (hβ : 0 < β) (he : β < α+2-d)
    (hM : 0 ≤ M) (hg : ∀ j, |g j| ≤ M) :
    ∃ c > 0, ∃ J > 0, ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ n : ℕ, 1 ≤ n*h^d →
      P.real {ω | ¬ Regular (fun l => Z l ω) L g i n η h γ α β M C} ≤
        J*n*Real.exp (-(c*n*h^(d+2))) := by
  obtain ⟨c,hc,J,hJ,C,hC,hv⟩ := estimate S hf hU hu ho hl hi hγ H hη hη' hβ he g hM
  refine ⟨c,hc,J,hJ,C,hC,?_⟩
  intro h hh hh' n hn
  apply le_trans _ (hv h hh hh' n hn)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω ha
  apply hω
  intro ζ hz hz' w
  let z := fun l => Z l ω
  obtain ⟨v,hsol,hb⟩ := exists_solution z n hi hM hg hh hη w
  refine ⟨⟨v,hsol,hb⟩,?_⟩
  intro u hu' htest k
  have hr : bounded z L n u M := by
    rcases htest with h|h
    · exact h
    intro j
    rw [h v hsol j]
    exact hb j
  rw [hu'.1]
  exact ha ζ hz hz' u hu' hr k

#print axioms label_regularity

end NonLocalLib.Application.G8.PowerBarrier
