module

public import NonLocalLib.Application.A7FifthNeumann
public import NonLocalLib.Kernel.SquareLoad
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A7 · L² and essential bounds for the same trajectory

Keep the variational rate in (27) throughout. The L² to L¹
map identifies the unique mild solution. The uniform comparison
is made directly on its L² lift.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.A7.Sixth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def Estimates (μ : Measure X) [IsFiniteMeasure μ] (b a c d : ℝ)
    (u : Lp ℝ 2 μ) (v : ℝ → Lp ℝ 2 μ) : Prop :=
  ∀ t, 0 ≤ t → ‖v t-center u‖ ≤ exp (-b*t)*‖u-center u‖ ∧
    ∀ᵐ x ∂μ, |(v t-center u : Lp ℝ 2 μ) x| ≤ (d+c*t)*exp (-b*t) ∧
      ∀ δ : ℝ, 0 < δ → b+δ ≤ a →
        |(v t-center u : Lp ℝ 2 μ) x| ≤ (d+c/δ)*exp (-b*t)

theorem simultaneous (k : Jump.Rate X) (hs : ∀ x y, k.k x y = k.k y x)
    (hm : μ.real univ ≠ 0) (u : Lp ℝ 2 μ) {a d : ℝ}
    (hd : 0 ≤ d) (h0 : ∀ᵐ x ∂μ, |(u-center u : Lp ℝ 2 μ) x| ≤ d)
    (hb : beta μ k.k ≤ a)
    (ha : ∀ᵐ x ∂μ, 0 ≤ (∫ y, k.k x y ∂μ) ∧ a ≤ (∫ y, k.k x y ∂μ)) :
    ∃ v : ℝ → Lp ℝ 2 μ, (∀ t, 0 ≤ t → forget μ (v t) =
        evolve (Jump.generator k k μ) (forget μ u) t) ∧
      Estimates μ (beta μ k.k) a (SquareOrder.ceiling μ k*‖u-center u‖) d u v := by
  obtain ⟨B,hB,he⟩ := square_action k k μ
  let w := fun s => evolve B u s - center u
  have hw (s : ℝ) : HasDerivAt w (B (w s)) s := by
    unfold w
    rw [map_sub,constant_equilibrium k B hB u,sub_zero]
    exact (Semigroup.derivative B u s).sub_const _
  have h₂ (s : ℝ) (ht : 0 ≤ s) : ‖w s‖ ≤ exp (-beta μ k.k*s)*‖u-center u‖ := by
    rw [← beta_eq k hs B hB]
    exact RayleighFlow.subtract B zeroAverage u (center u) (constant_equilibrium k B hB u)
      (fun t h => centered hm u _ (total k hs u _ h (he u t h))) ht
  have hw0 : w 0 = u-center u := by simp [w]
  refine ⟨evolve B u,he u,fun t ht => ⟨h₂ t ht,?_⟩⟩
  have h := SquareOrder.jump_bound k ht hd hb ha B hB w hw
    (by rwa [hw0]) (by rw [hw0]; exact h₂)
  dsimp only at h
  rw [hw0] at h
  exact h

#print axioms simultaneous

end NonLocalLib.Application.A7.Sixth
