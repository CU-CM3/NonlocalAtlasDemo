module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierGlobal
public import NonLocalLib.Application.G8PowerBarrierInterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · combining uniqueness and regularity without losing an exponent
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

theorem join_bounds {J a c : ℝ} (hJ : 0 < J) (ha : 0 < a)
    (d n : ℕ) (hh : 0 < h) (hh' : h ≤ 1) :
    J*n*Real.exp (-(c*n*h^(d+2))) + n/a*Real.exp (-(a*n*h^d)) ≤
      (J+1/a)*n*Real.exp (-(min c a*n*h^(d+2))) := by
  have ht := pow_le_pow_of_le_one hh.le hh' (show d ≤ d+2 by omega)
  have h1 : min c a*n*h^(d+2) ≤ c*n*h^(d+2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by positivity)) (by positivity)
  have h2 : min c a*n*h^(d+2) ≤ a*n*h^d :=
    mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (by positivity)) ht (by positivity) (by positivity)
  rw [add_mul,add_mul]
  rw [one_div,inv_mul_eq_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h1))
    (by positivity)) (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg h2)) (by positivity))

theorem connected_estimate (S : Sample P (Debias.law f) Z) (hf : Measurable f)
    (hU : 0 < U) (hu : ∀ᵐ y ∂volume, f y ≤ U)
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω) (hf' : Debias.law f Ωᶜ = 0)
    {κ l : ℝ} (hκ : 0 < κ) (hI : InteriorBalls Ω κ)
    (hl₀ : 0 < l) (hf₀ : ∀ᵐ y ∂volume.restrict Ω, l ≤ f y)
    (hl : ∀ j, L j ∈ Ω) (hi : Function.Injective L)
    (hγ : ContinuousOn γ (Ω \ range L)) (hp : ∀ x ∈ Ω \ range L, 0 < γ x)
    (H : Local L i γ f R p α b F D)
    (hη : Radial η B) (hη' : Voids.Profile η) (hβ : 0 < β) (he : β < α+2-d)
    (hM : 0 ≤ M) (hg : ∀ j, |g j| ≤ M) :
    ∃ c > 0, ∃ J > 0, ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ n : ℕ, 1 ≤ n*h^d →
      P.real {ω | ¬ Every (fun k => Z k ω) L g i n η h γ α β C} ≤
        J*n*Real.exp (-(c*n*h^(d+2))) := by
  obtain ⟨a,ha,hm⟩ := thick hκ hI hl₀ hf₀
  obtain ⟨c,hc,J,hJ,C,hC,hreg⟩ := label_regularity S hf hU hu ho hl hi hγ H hη hη' hβ he hM hg
  refine ⟨min c a,lt_min hc ha,J+1/a,by positivity,C,hC,?_⟩
  intro h hh hh' n hn
  exact (everywhere (M := M) S ho hΩ hf' hl hp hη hη' ha (hm h hh hh') hh hn).trans
    ((add_le_add (hreg h hh hh' n hn) le_rfl).trans (join_bounds hJ ha d n hh hh'))

end NonLocalLib.Application.G8.PowerBarrier
