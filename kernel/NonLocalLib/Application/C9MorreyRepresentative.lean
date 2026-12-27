module

public import NonLocalLib.Application.C9MorreyExtend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fractional Morrey inequality on the continuous representative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Morrey
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c d C t r : ℝ}
local notation "X" => Space n

open C9.Embedding Scale Rotation
open Dirichlet hiding far
open C10.Inversion (area)
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}

variable [Fact (1 ≤ ENNReal.ofReal r)]


theorem convergence {z : Graph n r} (hz : XS s z) :
    ∃ (F : ℕ → X → ℝ) (V : ℕ → LpV n r),
      (∀ i, ContDiff ℝ ∞ (F i)) ∧ (∀ i, HasCompactSupport (F i)) ∧
      (∀ i, (V i : X → X) =ᵐ[volume] C10.grad s (F i)) ∧ Tendsto V atTop (𝓝 z.snd) ∧
      ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 (z.fst x)) := by
  obtain ⟨Z,hZ,ht,he⟩ := graph_sequence hz
  unfold Test at hZ
  choose F hd hc hu hv using hZ
  refine ⟨F,fun i => (Z i).snd,hd,hc,hv,((WithLp.continuous_snd _ _ _).tendsto z).comp ht,?_⟩
  filter_upwards [he,ae_all_iff.mpr hu] with x hx hx'
  exact hx.congr' (Eventually.of_forall hx')

variable [NeZero n]

theorem morrey_graph (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (hsup : (n:ℝ) < s*r) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : Graph n r, XS s z →
      ∃ v : X → ℝ, Continuous v ∧ v =ᵐ[volume] (z.fst : X → ℝ) ∧
        ∀ x y, ‖v x-v y‖ ≤ M * ‖x-y‖^(s-n/r) * ‖z.snd‖ := by
  obtain ⟨M,hM,h⟩ := morrey_test hs hl hr hsup
  refine ⟨M,hM,?_⟩
  intro z hz
  obtain ⟨F,V,hd,hc,hg,ht,he⟩ := convergence hz
  let S := {x | Tendsto (fun i => F i x) atTop (𝓝 (z.fst x))}
  apply extend_estimate (S:=S) he (power_pos (conj_ex hr) hsup)
  intro x hx y hy
  change Tendsto (fun i => F i x) atTop (𝓝 (z.fst x)) at hx
  change Tendsto (fun i => F i y) atTop (𝓝 (z.fst y)) at hy
  exact le_of_tendsto_of_tendsto (hx.sub hy).norm (tendsto_const_nhds.mul ht.norm)
    (Eventually.of_forall fun i => h (F i) (V i) (hd i) (hc i) (hg i) x y)

-- claim: C9-t1-11@1
/-- Theorem 1.11. Each Bessel potential has a continuous representative
satisfying the estimate for every pair of points, with the gradient of
its unique completed graph element. No pointwise claim is made about
arbitrary modifications of this representative on a null set. -/
theorem fractional_morrey (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (hsup : (n:ℝ) < s*r) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : X → ℝ, BesselRange s u (ENNReal.ofReal r) →
      ∃ (z : Graph n r) (v : X → ℝ), Realizes s u z ∧ Continuous v ∧ v =ᵐ[volume] u ∧
        ∀ x y, |v x-v y| ≤ M * ‖x-y‖^(s-n/r) * ‖z.snd‖ := by
  obtain ⟨M,hM,h⟩ := morrey_graph hs hl hr hsup
  refine ⟨M,hM,?_⟩
  intro u hu
  obtain ⟨z,⟨hz,he⟩,_⟩ := (bessel_graph hs hl hr u).mp hu
  obtain ⟨v,hv,h',hb⟩ := h z hz
  exact ⟨z,v,⟨hz,he⟩,hv,h'.trans he,hb⟩

#print axioms fractional_morrey

end NonLocalLib.Application.C9.Morrey
