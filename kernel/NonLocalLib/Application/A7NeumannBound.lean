module

public import NonLocalLib.Application.A7RateFloor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A7 · Endpoint-sensitive essential bounds

Compare against the scalar envelope only after (29) has
been obtained for the actual L¹ mild solution. The small-set
argument supplies (28) without a strict inequality.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.A7.Sixth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open Jump.Square Real

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    {U : Set X} {J : X → ℝ}

open Metric

-- claim: A7-t4-2@1
/-- Theorem 4.2, p. 289, estimates (29) and (30). Write b for
the quotient infimum in (27). The bound on the centered solution
is (d + c t) exp(-bt) at the endpoint. If every row has mass at
least b + δ with δ positive, the bound is (d + c/δ) exp(-bt).
This does not assert the latter estimate under equality alone. -/
theorem neumann_bounds (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hJ : Continuous J) (hn : ∀ x, 0 ≤ J x) (he : ∀ z, J (-z) = J z)
    (u : SquareData U) :
    letI := finite_volume hb
    let μ := volume.restrict U
    let b := beta μ (fun x y => J (x-y))
    ∀ d : ℝ, 0 ≤ d → (∀ᵐ x ∂μ, |(u-center u : SquareData U) x| ≤ d) →
    (∀ x ∈ U, b ≤ ∫ y in U, J (x-y)) ∧
    ∃ (A : Mass U →L[ℝ] Mass U) (c : ℝ), 0 ≤ c ∧
      (∀ f, ∀ᵐ x ∂μ, A f x = ∫ y in U, J (x-y) * (f y-f x)) ∧
      ∀ w, Mild A (forget μ u) w →
        ∀ a : ℝ, b ≤ a → (∀ x ∈ U, a ≤ ∫ y in U, J (x-y)) →
          ∃ v : ℝ → SquareData U, (∀ t, 0 ≤ t → ⇑(v t) =ᵐ[μ] ⇑(w t)) ∧
            Estimates μ b a c d u v := by
  let _ := finite_volume hb
  intro μ b d hd h0
  refine ⟨rate_floor hU hb hJ hn he,?_⟩
  have hm : μ.real univ ≠ 0 := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact (ENNReal.toReal_pos (hU.measure_pos volume hne).ne'
      (isFiniteMeasure_restrict.mp (finite_volume hb))).ne'
  obtain ⟨k,hk,hs⟩ := restricted_rate hU hb hJ he
  have hi : ∀ᵐ x ∂μ, x ∈ U := ae_restrict_mem hU.measurableSet
  have heq : beta μ k.k = b := same_gap hU k hk
  refine ⟨Jump.generator k k μ,SquareOrder.ceiling μ k*‖u-center u‖,
    mul_nonneg (norm_nonneg _) (norm_nonneg _),?_,?_⟩
  · intro f
    filter_upwards [hi,Jump.act_ae k k f] with x hx eq
    change Jump.act k k f x = _
    rw [eq,Interaction.net]
    apply integral_congr_ae
    filter_upwards [hi] with y hy
    rw [Jump.transfer,hk x hx y hy,mul_sub]
  intro w hw a ha hr
  have hA : ∀ᵐ x ∂μ, 0 ≤ (∫ y, k.k x y ∂μ) ∧ a ≤ (∫ y, k.k x y ∂μ) := by
    filter_upwards [hi] with x hx
    rw [integral_congr_ae (hi.mono fun y hy => hk x hx y hy)]
    exact ⟨integral_nonneg fun _ => hn _,hr x hx⟩
  obtain ⟨v,hv,hh⟩ := simultaneous k hs hm u hd h0 (heq.le.trans ha) hA
  rw [heq] at hh
  refine ⟨v,fun t ht => ?_,hh⟩
  rw [hw.unique (show t ∈ Ici 0 from ht),← hv t ht]
  exact (forget_ae _).symm

#print axioms neumann_bounds

end NonLocalLib.Application.A7.Sixth
